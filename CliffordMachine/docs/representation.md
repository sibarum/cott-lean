# A better representation than the Hilbert vector

James · December 15, 2026

For one family of quantum circuits, the Clifford circuits, about `4n²` bits do exactly the job of a vector of `2ⁿ`
complex amplitudes. The fact is well known. What I have added is a machine-checked proof, in Lean 4, that the two
descriptions give every measurement record the same probability, and a hardware design that runs on the small one.

I'd value your eye on the mathematics. [What to check](#what-to-check) is the short list of definitions everything
rests on.

## The question

How much of the Hilbert-space description of a quantum computation is needed to carry the computation out, and how much
is bookkeeping? This note is about how to represent a computation. It isn't about factoring or cryptography.

Clifford circuits are my first test case, because there the answer is completely known.

## The circuits

A Clifford circuit uses three gates, and measurement:

- **H (Hadamard)** swaps the bit basis with the sign basis.
- **S** multiplies the 1 state by `i`, a quarter turn.
- **CZ** flips the sign of the state where both qubits are 1.
- **Measurement** is in the bit basis, at any point. Later gates may depend on earlier outcomes.

This is real quantum machinery. These circuits make superposition, interference, entanglement across any number of
qubits, and random measurement outcomes. Quantum error correction is largely built from them.

The Lean library also has X, Y, Z and CNOT as gates, which are all products of H, S and CZ.

What they lack is finer phases. Adding the eighth-turn gate T makes the set universal, meaning it can approximate any
quantum circuit. That's where this representation stops being efficient, and [the boundary](#where-it-stops) turns out
to be sharp.

## Two descriptions of the same state

- **Hilbert vector:** one complex amplitude for each of the `2ⁿ` bit strings. A gate costs on the order of `2ⁿ`
  operations.
- **Stabilizer tableau:** `2n` Pauli operators, meaning products of `X`, `Y` and `Z` on the qubits with a sign. The
  first `n`, the *stabilizers*, pin down the state: it is the only vector, up to a scalar, that all of them leave
  unchanged ([`Tracks.unique`][Tracks.unique]). The other `n`, the *destabilizers*, are there to make measurement
  cheap. Each operator takes `2n` bits and a sign bit, so the tableau is `2n(2n + 1)` bits.

The smallest interesting example is the entangled pair `(|00⟩ + |11⟩)/√2`. As a vector it is four amplitudes. As
stabilizers it is two operators, `XX` and `ZZ`: no other state is left unchanged by both.

| qubits | Hilbert vector, 16 bytes per amplitude | stabilizer tableau |
|---|---|---|
| 8 | 256 amplitudes, 4 KiB | 272 bits, 34 bytes |
| 16 | 65,536 amplitudes, 1 MiB | 1,056 bits, 132 bytes |
| 50 | about 10¹⁵ amplitudes, 16 PiB | 10,100 bits, about 1.3 KB |
| 1,000 | about 10³⁰¹ amplitudes, not storable | about 4 million bits, about 500 KB |

Time scales the same way. In a model that counts single bit operations, a gate costs at most `14n` on the whole tableau
([`gate_cost_le`][gate_cost_le]). A measurement costs at most `68n² + n` when its outcome is random
([`randomCost_le`][randomCost_le]), and at most `34n² + n` when it is determined
([`detCost_le`][detCost_le]).

## They give the same results

This is the Gottesman–Knill theorem, and the algorithm is Aaronson and Gottesman's. The main result of the Lean library
is the agreement itself, for every number of qubits:

```lean
theorem born_eq_machine (C : Circuit n) (s : List (ZMod 2)) :
    born C ket0 s = machine C init s
```

- **The left side** is the textbook calculation. [`born`][born] keeps all `2ⁿ` amplitudes, multiplies them by
  each gate's unitary, and measures by Born's rule. Its definition mentions no Paulis and no tableau.
- **The right side** is the tableau with one fair coin per measurement ([`machine`][machine]).
- **The statement** ([`born_eq_machine`][born_eq_machine]) is that every list of outcomes `s` has the same
  probability on both sides. It holds for every circuit `C` started from `|0…0⟩`, including circuits whose later gates
  depend on earlier outcomes.

The states agree too. After any run, the vectors that fit the final tableau are exactly the multiples of the vector the
textbook calculation ends with ([`run_state`][run_state]).

## Why it works

**Follow the operators, not the state.** A Clifford gate `U` turns every Pauli `P` into `U P U⁻¹`, which is again a
Pauli up to sign ([`decodeC_act`][decodeC_act]). So instead of evolving the state, evolve the operators that
pin it down. Gottesman called this the Heisenberg representation.

**Paulis are bit vectors.** Apart from its sign, a Pauli on `n` qubits is a pair `(x | z)` of `n`-bit vectors, a point
of F₂²ⁿ. Two of them commute exactly when the symplectic form `x·z' + z·x'` is 0 mod 2
([`commute_iff`][commute_iff]). Each gate acts linearly on these vectors ([`Gate.bits_add`][Gate.bits_add])
and preserves the form ([`Gate.symp_bits`][Gate.symp_bits]). Modulo Paulis and global phase, the Clifford group
is in fact all of Sp(2n, F₂). That last statement is standard; I haven't formalized it and nothing here uses it.

**Each gate is a few bit operations**, the same on every row, with `a` and `b` the qubits involved. The sign is updated
first, from the old bits:

```
H on a:     sign ^= x_a AND z_a;                    swap x_a and z_a
S on a:     sign ^= x_a AND z_a;                    z_a ^= x_a
CZ on a,b:  sign ^= x_a AND x_b AND (z_a XOR z_b);  z_a ^= x_b;  z_b ^= x_a
```

In Lean these are [`Gate.bits`][Gate.bits] and [`Gate.sgn`][Gate.sgn], and `decodeC_act` checks them against the
matrices.

**Measurement is a commutation check.** Measuring qubit `a` means measuring the operator `Z_a`.

- If `Z_a` commutes with every stabilizer, the outcome is already determined, and its value is the sign of a product of
  stabilizers ([`Tracks.deterministic`][Tracks.deterministic]).
- If it anticommutes with one, both outcomes are equally likely ([`random_equal`][random_equal]), and adding
  rows updates the tableau to the state after the measurement ([`Tracks.random`][Tracks.random]).

**What the vector spends its `2ⁿ` numbers on.** Dehaene and De Moor showed that every stabilizer state has one form in
the bit basis: equal weight on an affine subspace of F₂ⁿ, with phases `i^ℓ(x) · (−1)^q(x)`, where `ℓ` is linear and `q`
is quadratic. The full vector is a subspace, a linear form and a quadratic form, written out point by point. This is
cited, not formalized here.

## Where it stops

Two theorems mark the edge:

- **T leaves the Paulis.** It turns `X` into `(X + Y)/√2` ([`t_conj_x`][t_conj_x]), which is no Pauli with any
  phase ([`t_not_pauli`][t_not_pauli]). A tableau row has nowhere to put it.
- **One Fourier transform is inside, the next is outside.** A layer of H on every qubit *is* the Fourier transform over
  F₂ⁿ ([`hLayer_matC`][hLayer_matC]), and on a tableau it only swaps the `x` and `z` columns and fixes the
  signs ([`act_hLayer`][act_hLayer]). Shor's algorithm needs the transform over the integers mod `2^k`
  instead. Already for mod 4, on two qubits, it is not Clifford ([`qft4_not_clifford`][qft4_not_clifford]).

The second example sharpens "finer than a quarter turn". The transform mod 4 has only quarter-turn phases in its matrix,
but its circuit needs a *controlled* quarter turn, and that is already too much.

These theorems say that this representation has no rule for those gates. They don't say that no other efficient
representation exists.

## The hardware

I have an 8-qubit tableau written as digital logic in Verilog, sized for a Tiny Tapeout chip. It has been simulated and
synthesized, but not laid out or manufactured. Its gate rules are the ones above. Every gate takes one
clock cycle. A measurement takes one cycle when its outcome is random and nine when it is determined.

| check | result |
|---|---|
| Python reference model against Stim, Google's stabilizer simulator | 400 random circuits, 72,011 gates, 7,989 measurements: all match |
| Simulated Verilog against the reference model, whole tableau compared after every command | 300 circuits, 90,000 commands, 12,001 measurements: all match |
| Bug planted in the CZ sign rule | caught at the first CZ it affected |
| Synthesis to IHP 130 nm cells, 8 qubits with the chip's pin interface | 5,855 cells, 300 flip-flops, about 69,000 µm² of cells |
| Synthesis, 16 qubits, core only | 23,432 cells, 1,103 flip-flops, about 280,000 µm² of cells |

Doubling the qubits multiplies the cell area by about 4. It multiplies the Hilbert vector by 256.

The tests and the proofs cover different things. Stim is itself a tableau simulator, so the tests compare one tableau
with another. That the tableau *algorithm* agrees with the state vector is now a theorem, so it no longer needs a test.
That the *Verilog* carries out that algorithm is tested, not proved. The Verilog isn't in this repository, so these
figures are my own measurements and not something you can check here.

## What I take from it

**`2ⁿ` is the size of the space, not of the problem.** A circle drawn with a billion pixels is a large bitmap, but three
numbers describe it: its centre and its radius. Clifford circuits are a clean case of the same gap. Their states live in
a space of dimension `2ⁿ`, and `4n²` or so bits capture every one they can reach, with no approximation.

A short description alone is cheap, though. Any circuit is a short description of the state it makes. What matters is a
description you can *compute with*: one that is cheap to update at each gate and cheap to read at each measurement. The
tableau is both.

**Why I expect more cases like this.** Every efficient simulation method I know of works by finding structure that the
full vector ignores. Tableaus use the F₂ structure of Clifford circuits. Tensor networks use limited entanglement.
Decision diagrams use repetition. Stabilizer-rank methods allow some T gates, at a cost exponential in the number of
those gates rather than in the number of qubits.

The gap can also be startling. Aaronson and Gottesman showed that simulating Clifford circuits is complete for the class
⊕L, so these circuits are probably not even universal for *classical* computation. Here the Hilbert vector spends `2ⁿ`
complex numbers on something likely weaker than an ordinary computer.

**Where the claim stops.**

- **It can't hold for every state.** Most states in the space have no short description of any kind. Each method above
  works on a family with structure, and which computations have usable structure is the real question.
- **It probably can't hold for every circuit.** If every quantum circuit had a description that is cheap to find, update
  and sample from, ordinary computers could simulate quantum ones efficiently (BQP = BPP). Most complexity theorists
  believe that's false, though it's unproven.
- **The Hilbert space is still the reference.** The tableau is correct *because* it matches the Hilbert-space
  calculation, and that is exactly what the theorem says. My claim is about which data structure to compute with, not
  about which theory to reason in.

## What to check

Lean checks the proofs. It can't check that the statements say what I claim they say, and that is where a reader helps
most. `born_eq_machine` rests on a few definitions:

| definition | what it should be |
|---|---|
| [`Circuit`][Circuit] | a sequence of gates and measurements, the later steps allowed to depend on outcomes |
| [`Gate.mat`][Gate.mat], [`Gate.matC`][Gate.matC] | each gate's textbook matrix, over the Gaussian integers and then with H's factor `1/√2` |
| [`collapse`][collapse], [`born`][born] | measurement and Born's rule on the full vector |
| [`init`][init], [`measureZ`][measureZ] | the starting tableau and the measurement rule |
| [`machine`][machine] | the tableau run with fair coins |

To run it yourself, with Lean installed:

```
git clone -b develop https://github.com/sibarum/cott-lean.git
cd cott-lean
lake exe cache get
lake build CliffordMachine
```

Every declaration is also checked to use only Lean's three standard axioms, so no proof is left unfinished. That check
runs [on every push](https://github.com/sibarum/cott-lean/actions/workflows/build.yml). The theorem links in this note
point to one fixed commit, [`510ae05`](https://github.com/sibarum/cott-lean/tree/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine), so they stay
put as the library grows. The library's [README](../README.md) lists everything else it proves.

## References

- Daniel Gottesman, *The Heisenberg Representation of Quantum Computers*, 1998.
  [arXiv:quant-ph/9807006](https://arxiv.org/abs/quant-ph/9807006)
- Scott Aaronson and Daniel Gottesman, *Improved Simulation of Stabilizer Circuits*, Phys. Rev. A 70, 052328 (2004).
  [arXiv:quant-ph/0406196](https://arxiv.org/abs/quant-ph/0406196)
- Jeroen Dehaene and Bart De Moor, *The Clifford group, stabilizer states, and linear and quadratic operations over
  GF(2)*, Phys. Rev. A 68, 042318 (2003). [arXiv:quant-ph/0304125](https://arxiv.org/abs/quant-ph/0304125)
- Sergey Bravyi and David Gosset, *Improved Classical Simulation of Quantum Circuits Dominated by Clifford Gates*,
  Phys. Rev. Lett. 116, 250501 (2016). [arXiv:1601.07601](https://arxiv.org/abs/1601.07601)
- Craig Gidney, *Stim: a fast stabilizer circuit simulator*, Quantum 5, 497 (2021).
  [arXiv:2103.02202](https://arxiv.org/abs/2103.02202)

<!-- Lean declarations, at a fixed commit. -->

[Circuit]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L38
[Gate.bits]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Gates.lean#L58
[Gate.bits_add]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Gates.lean#L98
[Gate.mat]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Matrices.lean#L114
[Gate.matC]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Matrices.lean#L314
[Gate.sgn]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Gates.lean#L66
[Gate.symp_bits]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Gates.lean#L162
[Tracks.deterministic]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/States.lean#L113
[Tracks.random]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/States.lean#L143
[Tracks.unique]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L332
[act_hLayer]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Fourier.lean#L241
[born]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L48
[born_eq_machine]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L228
[collapse]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L35
[commute_iff]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Pauli.lean#L182
[decodeC_act]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Matrices.lean#L347
[detCost_le]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Cost.lean#L330
[gate_cost_le]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Cost.lean#L196
[hLayer_matC]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Fourier.lean#L201
[init]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Tableau.lean#L37
[machine]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L56
[measureZ]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Tableau.lean#L305
[qft4_not_clifford]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Fourier.lean#L415
[randomCost_le]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Cost.lean#L309
[random_equal]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/States.lean#L176
[run_state]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Hilbert.lean#L402
[t_conj_x]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Phases.lean#L96
[t_not_pauli]: https://github.com/sibarum/cott-lean/blob/510ae051113a7e95582e654a244a05f4e08a7134/CliffordMachine/Phases.lean#L118
