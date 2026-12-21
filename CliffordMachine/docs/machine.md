# The Clifford machine: design and progress

The living successor of the handoff document
[Clifford machine on silicon](https://claude.ai/artifact/NY89Vij4YkiURy2BUeAGvP) (2026-12-15). The handoff
stays as it was written; this file is the current design and is edited as the implementation moves. When the two
disagree, this one is right, and the reason is under [Changes from the handoff](#changes-from-the-handoff).

[Memory: tableau vs. state vector](representation.md) compares the sizes from 8 to 1,000 qubits, and says why a tableau can
replace the state vector for these circuits.

Last change 2026-12-20.

## Where it stands

| # | milestone | state | where |
|---|---|---|---|
| 1 | Encoding, `g`, symplectic gates, abelian diagonal layer (theorems 1–7) | **done** | `Pauli.lean`, `Gates.lean` |
| 2 | Matrix agreement, CZ as Ising coupling (8, 9) | **done**, for every `n` | `Matrices.lean`, `Phases.lean` |
| 3 | `rowsum`, invariants, order-free reduction (10–12) | **done** | `Pauli.lean`, `Tableau.lean` |
| 3b | `T` has no row rule (13) | **done** | `Phases.lean` |
| 3c | Outcomes are right about the state (added here) | **done** | `States.lean` |
| 3d | Cost and depth bounds (added here) | **done** | `Cost.lean` |
| 3e | The oscillator picture: descent, Ising on bits, pinning (added here) | **done** | `Kuramoto.lean` |
| 3f | The packed 32-bit layout computes the row rules (added here) | **done** | `Packed.lean` |
| 3g | The same results as the full state vector (added here) | **done** | `Hilbert.lean` |
| 3h | The Fourier transform is the `H` layer; the `ZMod 4` QFT is not (added here) | **done** | `Fourier.lean` |
| 3i | Spectra of Hamiltonians: tapering, an error bar, and H₂ solved (added here) | **done** | `Spectrum.lean`, `Hydrogen.lean` |
| 3j | The lowest two levels of H₄, by certificate (added here) | **done** | `Certificate.lean`, `H4Near.lean`, `H4Far.lean` |
| 3k | The same simulator over `ℤ[i]`, with the scale and the ratio deferred (added here) | **done** | `Integral.lean` |
| 3l | The deterministic measurement on the columns, with no row copied out (added here) | **done** | `Columns.lean` |
| 4 | SupirVast kernels for `H`, `S`, `CZ`, `X`, `Z`, and `Y`, `CNOT` | **done** | `kernels/` |
| 5 | SupirVast `measureZ`: neither row-major nor transpose, see below | **done** | `kernels/` |
| 6 | Validation on random circuits | against two simulators of our own; **not yet Stim** | `kernels/src/test` |
| 7 | Scaling: gates per second against Stim, up to the memory limit | first timings only, no comparison | `Timing.java` |
| 8 | Rotors and Bell correlations: the middle drops out, CHSH to `2√2`, Mermin's three settings, GHZ on `n` records, the meeting as the comparison of records (a new direction, added here) | **proved**, 253 theorems in `Rotors.lean` and 11 in `AharonovBohm.lean`, W states included; the rule and no signalling derived from totality at each end; noncontextuality and coins derived with polarization and path, from detectors that read their own amplitude; two photons with paths, Hong–Ou–Mandel, the delayed-choice eraser, the complex rule from the real one, and Aharonov–Bohm as the loop between two arms | `Rotors.lean`, `AharonovBohm.lean`, [rotors-and-bell.md](rotors-and-bell.md) |

## Goal

A machine on mainstream silicon (GPU-style or ASIC, `N` cores) that copies both the shape and the algebra of a
quantum computer. The first milestone is the Clifford part alone: `H`, `S`, `CZ` and `Z` measurement, simulated
exactly with a stabilizer tableau and written as SupirVast compute kernels. By the Gottesman–Knill theorem that
part is efficient on classical hardware, so the milestone is known to be reachable. `T` makes the gate set
universal and is out of scope for now.

The Lean library is the specification. A kernel implements a rule that is proved here, and cites it by name.

## Architecture

`N` cores, and a shared read/write block for every pair, `N(N − 1)/2` links. Core `i` holds a phase `θ_i`, with
Kuramoto / XY dynamics:

```
H        = − Σ J_ij cos(θ_i − θ_j)
dθ_i/dt  = ω_i + Σ_j K_ij sin(θ_j − θ_i)
b        = (1 − cos θ) / 2          θ = 0 reads 0, θ = π reads 1
```

A two-qubit phase belongs to the pair, so `CZ` lives in the shared block. Its link phase is `π · b_i · b_j`, which
is the Ising exponent with `cos θ` for `Z` (`link_phase`), and `CZ` itself is that coupling run for a quarter turn
(`cz_ising`).

A caution kept from the handoff: a cosine from continuous phases is classical. Bell's correlation is a cosine of
*binary outcomes*, and the sign of hidden local phases gives a zigzag instead. Any quantum-like behavior has to
show up in the phase-to-bit step.

Nothing in the Clifford milestone uses the oscillator dynamics. It is bits throughout.

### What the dynamics does

`Kuramoto.lean` proves the following, for symmetric links `K`. It adds one term the handoff does not have, a *pinning*
`− s · sin(2θ_i)` that pulls each phase towards `0` or `π`; `s = 0` is the plain model. `κ_i = Σ_j |K_ij|` is the
total link strength at core `i`. The statements about bits take `ω = 0`.

| statement | Lean |
|---|---|
| A trajectory never raises the energy, which falls at the rate `Σ (dθ_i/dt)²` | `energy_flow`, `energy_antitone` |
| Two cores can lock exactly when their frequencies differ by at most `2k` | `two_cores`, `lock_iff` |
| On bits the energy is Ising's, up to a constant | `energy_ofBits` |
| Every bit string is stationary | `field_ofBits` |
| On bits, `CZ`'s link phase is three links: core to core, and each core to a reference at phase `0` | `link_phase_links` |
| With no negative link, all phases equal is a ground state | `sync_ground` |
| Without pinning, the antiferromagnetic triangle reaches `−3/2`, its minimum; bits stop at `−1` | `triangle_phases`, `triangle_bound`, `triangle_bits` |
| With `s ≥ 2κ_i` at every core, rounding to bits never raises the energy, so an Ising ground state is a ground state of the phases | `energy_round_le`, `ising_ground` |
| With `s > κ_i` at every core, every bit string is a strict local minimum | `bits_strict_min` |
| A local readout cannot give the correlation `cos(a − b)` | `chsh`, `no_local_cosine` |

Three consequences for the design:

* **The plain model's ground state can leave the bits** when links conflict, so a bit machine needs the pinning. It
  also needs a reference: without pinning, only phase differences matter (`field_shift`).
* **Pinning strong enough to make bits correct also makes every bit string a trap.** At a fixed `s ≥ 2κ` the right
  answer is the lowest point, but a flow that starts near any bit string has nowhere lower to go nearby. Finding the
  ground state needs something more, such as raising `s` slowly or adding noise, and nothing here says that works.
* **The phase-to-bit step has to be nonlocal** to look quantum. `no_local_cosine` covers every readout in which a
  core's bit depends only on its own setting and on a shared hidden state (finitely many), so the pair blocks would
  have to take part in it.

## Specification for the kernels

### Data

Column-major, packed in 32-bit words, one bit per row, `2n` rows: destabilizer `i` is row `i`, stabilizer `i` is
row `n + i` (`inl i` and `inr i` in Lean).

```
xcol[a], zcol[a] : uint[ceil(2n / 32)]
rcol             : uint[ceil(2n / 32)]
```

Start: `x` is the identity on the destabilizers, `z` the identity on the stabilizers, `r = 0` (`init`).

### Gates

Every bit on the right is read before the gate writes, and the sign is written first.

| gate | rule, on every row | Lean |
|---|---|---|
| `H a` | `r ^= x[a] & z[a]; swap(x[a], z[a])` | `hBit`, `hRow` |
| `S a` | `r ^= x[a] & z[a]; z[a] ^= x[a]` | `sBit`, `sRow` |
| `X a` | `r ^= z[a]` | `Gate.sgn`, `xRowOp` |
| `Y a` | `r ^= x[a] ^ z[a]` | `Gate.sgn`, `yRowOp` |
| `Z a` | `r ^= x[a]` | `Gate.sgn`, `zRowOp` |
| `CZ a b` | `r ^= x[a] & x[b] & (z[a] ^ z[b]); z[a] ^= x[b]; z[b] ^= x[a]` | `czSgn`, `czBits`, `czRow` |
| `CNOT a b` | `r ^= x[a] & z[b] & (x[b] ^ z[a] ^ 1); x[b] ^= x[a]; z[a] ^= z[b]` | `cnotSgn`, `cnotBits`, `cnotRow` |

`Z`, `S` and `CZ` may be applied in any order inside a layer, for any indices, shared ones included
(`Diag.act_comm`). `CZ a a` does nothing (`Diag.act_CZ_self`). `CNOT` needs two different qubits.

### rowsum

Row `h` becomes row `i` times row `h`. With `u` the bits of row `i` and `v` those of row `h`:

```
plus  = x1&z1&~x2&z2 | x1&~z1&x2&z2 | ~x1&z1&x2&~z2
minus = x1&z1&x2&~z2 | x1&~z1&~x2&z2 | ~x1&z1&x2&z2
total = 2 r[h] + 2 r[i] + popcount(plus) − popcount(minus)      mod 4
r[h]  = bit 1 of total
x[h] ^= x[i];  z[h] ^= z[i]
```

The masks are `plusMask` and `minusMask`, and the popcount form is `gSum_popcount`. The terms of each mask are
disjoint, so `|` and `^` agree.

### measureZ a, with random bit c

1. Find the first stabilizer `p` with `x[p][a] = 1` (`pivot`).
2. If there is one: `rowsum(i, p)` for every other row with `x[i][a] = 1`, in parallel (`rowsum_parallel`); copy
   row `p` to row `p − n`; set row `p` to `(−1)^c Z_a`; the outcome is `c`.
3. If there is none: multiply together the stabilizers `n + i` whose destabilizer `i` has `x[i][a] = 1`, as a tree
   in any shape (`Valid.reduction_eq_scratch`); the outcome is the sign. The tableau does not change.

**Row `p − n` in step 2.** It anticommutes with the pivot, so its total is always odd (`step1_total_odd`), and
circuits do reach it (`odd_total_occurs`: `S` then `H` on one qubit). Its new contents are meaningless and the
copy overwrites them. A kernel should skip the row, or at least not assert that totals are even there. On every
other row the total is even (`step1_total_even`).

### The same on packed words

`Packed.lean` writes all of the above on 32-bit words and proves it equal to the row rules, for every `n`. Row `k` is
bit `k % 32` of word `k / 32` (`slot`, `addr`). A kernel can be copied from these definitions.

| kernel | definition | theorem |
|---|---|---|
| Gates, 32 rows per word | `Packed.act` | `decode_act` |
| Pivot search | `pivotW` | `pivotW_eq` |
| All `rowsum`s of step 2 at once, on the columns | `step1W`, `stepPhase` | `decode_step1W` |
| The whole of step 2 | `randomW` | `decode_randomW` |
| One `rowsum`, row-major, with `BIT_COUNT` | `PRow.mul` | `PRow.unpack_mul` |
| Step 3, in order or as any tree | `scratchW`, `PRow.Tree` | `unpack_scratchW`, `tree_scratch` |
| Step 3 on the columns (`Columns.lean`) | `detW`, `detQubit` | `detW_eq` |
| A whole circuit | `runW` | `runW_correct`, `runW_init` |
| The same with step 3 on the columns, which is what the kernels do | `runC` | `runC_correct`, `runC_init` |

What a kernel has to respect:

* **Mask the pivot search.** The stabilizers start at bit `n`, inside a word unless `32 ∣ n`, and the last word can have
  bits past row `2n − 1`. `stabMask` covers both ends.
* **Unused bits in the columns are harmless.** Gates and step 2 may leave anything there.
* **Unused bits in a copied-out row are not.** They would be counted, so the left factor of a row-major `rowsum` needs
  them `0` (`PRow.Clean`). Copying out sets them to `0`, and products keep them so.
* **The total may wrap.** It is only read mod 4, so 32-bit arithmetic is enough.

**Step 2 needs no row-major copy.** For each word of rows, go over the qubits once. Each qubit spreads the pivot's `x`
and `z` bits to whole words, forms the two masks, and adds them into a mod 4 counter kept as two words, one for the low
bits and one for the high:

```
lo', hi' = lo ^ plus ^ minus,  hi ^ (lo & plus) ^ (~lo & minus)
r       ^= (spread(r[p]) ^ hi) & selected
```

**Step 3 needs none either** (`Columns.lean`). Multiply the marked stabilizers in row order. Before each one, the scratch
row's bits at a qubit are the parities of the bits of the marked rows above it, which is a running parity down that
qubit's own column. So every qubit finds its part of the phase alone, and the parts are added mod 4. The marks are the
destabilizers' `x` column moved up by `n` rows:

```
sel       = up(x[a], n) & stabMask
ux, uz    = x[j] & sel,  z[j] & sel
vx, vz    = running(ux) ^ ux ^ carry_x,  running(uz) ^ uz ^ carry_z     carry: the parity of the words before
total    += popcount(plus) − popcount(minus)                            over the words, then over the qubits
total    += 2 · popcount(r & sel)                                       once
outcome   = bit 1 of total
```

The order is the reverse of `scratch`'s, so unlike the rest of the layout this is only right on a valid tableau
(`Valid`), which every circuit from `|0…0⟩` keeps.

## The kernels

`kernels/` is a Maven project beside the Lean library: the packed layout in SupirVast's core IR (`Kernels.java`), and a
machine that runs a `Circuit` with it on the GPU, or on SupirVast's CPU backend (`CliffordMachine.java`). It builds
against the published `0.2.4-SNAPSHOT` with `mvn test`.

A circuit is cut into segments, a run of gates and then at most one measurement, and a segment is five passes. Which
segment, and which kind of measurement, is read on the device, so the same 64 recorded steps run any circuit in one
submission each.

| pass | one invocation per | rule |
|---|---|---|
| `gates` | word of rows | `Packed.act`, for the whole run of gates |
| `pivot` | word of rows | `pivotW`, by an atomic minimum |
| `qubits` | qubit | with a pivot, its row's bits spread; without one, `detQubit` |
| `random` | word of rows | `randomW` |
| `advance` | the machine | writes the outcome, moves to the next segment |

**A run of gates needs no barrier at all.** `row_act` says a gate's output word depends on the input words of the same
number alone, so one invocation owns a word of rows and carries it through every gate.

**What is tested** (`CliffordMachineTest`). On the GPU and on the CPU backend, outcomes and the whole final tableau
against the rules written row by row, for 16 sizes from 1 to 100 qubits chosen around the edges of a word; on the GPU also
at 1,000 qubits, over circuits longer than one upload, and against the full state vector over the Gaussian integers up to 8
qubits. Breaking a kernel on purpose in four places, one at a time, failed the tests each time.

**First timings** (2026-12-16, RTX 5070 Ti Laptop, one run each of `Timing.java`, random `H`, `S`, `CNOT`, upload and
readback included; not compared with any other simulator):

| qubits | gates per second | random measurement | deterministic measurement |
|---|---|---|---|
| 100 | 5.8 million | 57 µs | 37 µs |
| 1,000 | 3.0 million | 204 µs | 26 µs |
| 10,000 | 2.3 million | 6,100 µs | 197 µs |

The random measurement is the slow one at 10,000 qubits: each word of rows walks all `n` qubits with a stride of a
whole column. Nothing has been tuned.

## Against the full state vector

`Hilbert.lean` defines the naive simulator without mentioning Paulis. It keeps all `2^n` amplitudes, a gate multiplies
them by its unitary, and a measurement erases the amplitudes that disagree with the outcome (`collapse`), with
probability `‖P ψ‖² / ‖ψ‖²` (`born`). The machine is `measureZ` with one fair coin per measurement (`machine`). Both
start from `|0…0⟩`.

| statement | Lean |
|---|---|
| Every list of outcomes has the same probability, for every circuit, even when later steps depend on earlier outcomes | `born_eq_machine` |
| The same from any valid tableau that is right about a nonzero vector | `Tracks.born_eq` |
| For a fixed circuit with `m` measurements, that probability is the number of coin strings on which `run` prints the list, over `2^m` | `born_eq_count` |
| The same for the packed machine, `runW` | `born_eq_countW` |
| A tableau determines its state, up to a scalar | `Tracks.unique` |
| After any run, the vectors that fit the tableau are exactly the multiples of the naive simulator's vector | `run_state` |

The scalar is the length and the global phase, which no measurement sees (`born_smul`). The agreement is about Clifford
gates and `Z` measurements only: `T` has no row rule, and an input vector that is not a stabilizer state has no tableau.
It also gives milestone 6 its exact target: validation on random circuits tests the compiled kernels, not the algorithm.

### Without leaving the integers

`Hilbert.lean` is stated over `ℂ` and divides at every measurement, but neither is needed. `Matrices.lean` already keeps
a gate as an exact matrix over `ℤ[i]` with its squared scale beside it (`Gate.mat`, `Gate.scale`), the factor `1/√2`
entering only in `Gate.matC`. `Integral.lean` does the same for the state and for the probability.

| statement | Lean |
|---|---|
| The amplitudes are Gaussian integers; a gate multiplies by `Gate.mat` | `IState`, `toState_mulVec` |
| The squared length is a natural number, `re² + im²` summed, with no square root | `inorm`, `ilen2`, `ilen2_toState` |
| The ℂ simulator's vector is the integral vector over `√escale`, one natural number for the whole run | `collapsed_eq` |
| Born's rule is a pair of naturals, never reduced; the probability is the first over the second | `iborn`, `born_toState` |
| From `\|0…0⟩`, and so for the tableau machine too | `born_eq_iborn`, `machine_eq_iborn` |

So the content of `Hilbert.lean` is a reading of integer data. The quotients it applies — the scale `1/√2` per `H`, and
the division of one length by another — are both deferrable to the last step, and the pair `(1, 2)` is as good an
answer as `1/2`. `born` is `noncomputable`; `iborn` is not, and the file evaluates a Bell pair to show it: the
agreeing outcomes come out `(1, 2)` and the disagreeing ones `(0, 2)`, the denominator recording the measurement
that was random whether or not the numerator vanished.

This changes no boundary. It is tempting to read `t_not_pauli` as a failure of normalization, since the offending
object is `(X + Y)/√2`; it is not. With the scale deferred that is the integral matrix `X + Y` with scale `2`, an
ordinary value here. What has no row rule is a *sum of two* Pauli strings, which is a statement about rank and not
about scale — and `qft4_not_clifford` is already proved in the form that admits any scaling of the matrix. The
projective quotient the tableau imposes costs two numbers to undo, and undoing it buys nothing past Clifford.

What is deliberately not imported is the other flavour of unquotienting. A `+` that counts exact cancellations is
non-associative by design, and `Reduction.eval_eq_of_perm` — order-free reduction, theorem 12 — is what licenses the
parallel tree and so `scratch_log_depth`. In this machine order-freedom is the parallelism, so a residual that
breaks it would cost the one complexity result the architecture leans on.

## The Fourier transform

Over the group `(ZMod 2)^n` the Fourier transform is the Walsh--Hadamard transform, and the machine already has it.
`Fourier.lean` defines `fourierMat n`, the matrix `(−1)^(c·b)/√2^n`, and proves it is the `H` layer and what that
layer does to a row.

| statement | Lean |
|---|---|
| The product of the `n` unitaries `H a` is `fourierMat n` | `hLayer_matC` |
| `fourierMat` is unitary | `fourierMat_unitary` |
| It conjugates a Pauli to a Pauli: `F · P = (hAllRow P) · F` | `fourier_row`, `fourier_conj` |
| On the tableau the layer *is* `hAllRow`: swap the `x` and `z` columns, XOR the `Y` count into the sign | `act_hLayer` |
| The transform of a stabilizer state is a stabilizer state, with the swapped tableau | `Tracks.fourier`, `Valid.fourier` |
| A stabilizer with no `z` bits kills every Fourier amplitude off the hyperplane its `x` column names | `Tracks.fourier_support` |
| The transform of `\|0…0⟩` is flat | `fourier_ket0` |
| Every entry has modulus `2^(−n/2)`: the `Z` and Fourier bases are mutually unbiased | `fourier_abs`, `fourier_normSq` |
| The transform keeps lengths, which is Parseval here | `len2_fourier` |
| The whole layer on one row is `2n` bit operations, all of it one parity | `hAllProg_val`, `hAllProg_cost` |
| On the tableau that is `4n²` operations and `2n` deep, one processor per row | `hAllProg_tableau_cost`, `hAllProg_depth` |

So this transform asks for no machinery of its own. In the packed layout the layer is a relabeling of the column
words, not a kernel, and `Tracks.fourier_support` locates the weight from `2n` rows without touching a state vector.
The cost line is worth reading carefully: `hAllProg` charges nothing for the swap, because rewiring is free in this
model, so all `2n` operations a row are the `Y` mask and its parity. The `n` gates taken one at a time would cost
`14n` a row. The depth `2n` is that parity, counted along a row; with a processor per qubit as well the `AND`s are
one step and the parity a tree of depth `⌈log₂ n⌉`, but this model has no such measure and nothing here proves it.
Bernstein--Vazirani and Simon's problem over `(ZMod 2)^n` are circuits of these gates whenever their oracle is linear.

**The other Fourier transform is not here and cannot be.** `QFT` over `ZMod 2` is `H`; over `ZMod 4` it already falls
off the quarter-turn lattice (`qft4_not_clifford`). The proof is the kind `t_not_pauli` uses: if some Pauli `Q` had
`F · Z₀ = Q · F`, then reading three entries forces `Q`'s `x` bits to vanish and its sign to be both `+1` and `−1`.
Conjugating `Z` by `F` is `((1+i)/2)·X₄ + ((1−i)/2)·X₄⁻¹`, eight nonzero entries where a two-qubit Pauli string has
four. This is not a gap in the design: a tableau-native extraction of `ZMod (2^n)` modes would put Shor's algorithm
inside the cost model below, against Gottesman--Knill. The cost of that transform shows up as `T` count and
stabilizer rank, which is the open question under [`T` and the quarter-turn lattice](#open-questions), not as a
second machine beside this one.

## Eigenvalues

A Hamiltonian is a sum of Pauli strings, and a gate acts on its strings by the same row rules as on the tableau
(`Ham.act`). So the gate kernels can run on a table of Hamiltonian terms instead of the `2n` rows. A gate only relabels
strings, so it cannot diagonalize anything by itself. What it does is bring a problem to a form that splits.

| statement | Lean |
|---|---|
| A gate keeps the spectrum, with multiplicities | `Ham.charpoly_act` |
| If no term flips qubit `a`, the spectrum is that of two Hamiltonians with one qubit less | `Ham.charpoly_taper` |
| Some eigenvalue is within `‖H ψ − E ψ‖ / ‖ψ‖` of `E` | `exists_eigenvalue_near` |
| For `\|0…0⟩`, the energy and that distance are read off the first column of the matrix | `Ham.ket0_error_bar`, `Row.mat_col_zero` |
| H₂ in a minimal basis: three `CNOT`s and eight blocks of one qubit | `H2.charpoly_blocks` |
| All sixteen levels of it in closed form, for every value of its eight coefficients | `H2.charpoly_levels`, `H2.spectrum_eq` |
| The ground state at 1.4 and at 5 bohr is the level called `ground` | `H2.near_isLeast`, `H2.far_isLeast` |
| At 5 bohr the triplet is 2.61 to 2.62 millihartree above it | `H2.far_gap` |

The last line is a warning for any search over stabilizer states. Pulled apart, the molecule has an exact level with the
wrong spin just above the ground state, so a good energy does not mean the right state. The error bar does not help: it
says that *some* eigenvalue is near.

### H₄, by certificate

Four hydrogen atoms in a row are eight qubits and 185 strings. No square root solves its blocks, so its levels are
bounded instead. `Certificate.lean` checks `H − λ = GᵀG + E`: `G` is found in floating point and rounded, so `GᵀG` is
positive whatever it is, and `E` is small enough to be diagonally dominant. Nothing exact is factored, so the numbers stay at
ten digits or so. Lifting the ground state by `w wᵀ` first and checking again bounds the second level.

| spacing | ground level | every other level is at least | Lean |
|---|---|---|---|
| 1.8 bohr | −2.175412 to −2.175411 | −1.917671 | `H4Near.levels` |
| 4.5 bohr | −1.875204 to −1.875203 | −1.870788 | `H4Far.levels` |

So the ground state is simple, and the gap above it is certified too: at 4.5 bohr it is over 4.4 millihartree. The state with
every spin up is an exact level at −1.859299 there (`H4Far.allUp`), 15.9 millihartree above the ground state. A search over stabilizer
states without a penalty on the spin ended at that energy. A certified gap is what tells the two apart: a level
below it can only be the ground state.

The certificate does not use tapering. It sorts the basis states into blocks by what the strings connect, which keeps the numbers of
electrons of each spin apart and not only their parities: the largest block is 20, where tapering leaves 32.

**Measured, not proved** (2026-12-15, hydrogen chains and spin models up to 12 qubits, outside the repository). Near
equilibrium no stabilizer state found was better than Hartree–Fock. For stretched chains in local orbitals it was much
better, but without a penalty on the spin the search usually ended on an exact level above the ground state, for H₂ the
triplet. Rotating by a Clifford gave no reliable saving in basis states. None of these uses is new: tapering is Bravyi et al., the search is CAFQA.

## What the rules cost

`Cost.lean` counts elementary bit operations in a ticked monad (`Counted`), whose primitives are `andB`, `xorB`
and `notB`, one operation each, and `popcount`, charged `n` for an `n`-bit mask (on hardware it is one `BIT_COUNT`
per word, so the charge is an upper bound). Each program is proved to compute the rule it implements
(`rowProg_val`, `rowsumProg_val`), so these are the costs of *these* algorithms rather than a separate account of
them.

| | bit operations | depth, one processor per row |
|---|---|---|
| one gate, whole tableau | `≤ 14n` (`gate_cost_le`) | `≤ 7` (`gate_depth_le`) |
| one `rowsum` | `= 34n` (`rowsumProg_cost`) | |
| measurement, random | `≤ 68n² + n` (`randomCost_le`) | |
| measurement, deterministic | `≤ 34n² + n` (`detCost_le`) | `⌈log₂ n⌉` rowsums (`scratch_log_depth`) |

With the correctness theorems, the first lines are Gottesman–Knill for this algorithm, stated rather than cited: a
gate is `O(n)` and a measurement `O(n²)`.

The last line is the one worth having. `Reduction.eval_eq_of_perm` said the deterministic product may be taken in
any order; `scratch_log_depth` says a *balanced* order exists, so that measurement is `O(log n)` deep rather than
`O(n)`. That is the shape of Aaronson and Gottesman's result that simulating stabilizer circuits is complete for
`⊕L ⊆ NC²`: the parallelism the architecture is built around is a property of the problem, not of this encoding.
The same result says the Clifford milestone cannot show quantum advantage, since a problem in `NC` is one an
ordinary parallel machine solves. The interest has to live past Clifford.

**What the model assumes.** Each primitive takes bits and returns a bit, so an operation cannot hide inside an
argument unless a compound expression is written there by hand. That discipline is the one thing a reader checks,
as in any cost model, and the proofs take it as given. Rewiring is free — `H`'s swap of the `x` and `z` words costs
nothing — while every XOR and AND is counted.

## The thirteen theorems

| # | handoff | Lean |
|---|---|---|
| 1 | `symp` is symmetric and bilinear | `symp_comm`, `symp_add_left`, `symp_smul_left` |
| 2 | `g` is correct, and in `{−1, 0, 1}` | `σ_mul`, `gInt_range`; for strings `decode_mul` |
| 3 | Commute exactly when `symp = 0` | `Pauli.commute_iff`, and `Pauli.anticommute` otherwise |
| 4 | Gates are symplectic | `Gate.symp_bits` |
| 5 | Gates are homomorphisms, signs included | `Pauli.act_mul`; on rows `Row.act_mul` |
| 6 | Gate orders | `H_H`, `S_S`, `S_four`, `Z_Z`, `CZ_CZ`, `CZ_symm` |
| 7 | The diagonal layer is abelian | `Diag.act_comm` |
| 8 | Matrix agreement | `mat_decode` over `ℤ[i]`, `decodeC_act` over `ℂ`, `matC_unitary` |
| 9 | CZ as Ising coupling | `cz_ising` |
| 10 | `rowsum` is well formed | `Row.total_even_iff`, `Row.toPauli_mul` |
| 11 | Invariants are preserved | `valid_init`, `Valid.act`, `Valid.measureZ`, `valid_run` |
| 12 | Order-free reduction | `Reduction.eval_eq_of_perm` |
| 13 | Quarter-turn lattice | `decodeC_act` for the Clifford side; `t_conj_x`, `t_not_pauli` for `T` |

Beyond the list: `CZ` is `CNOT` between two `H` on the target, on rows and as matrices (`H_CNOT_H`, `hMat_cnot_hMat`,
`matC_H_CNOT_H`), the `2n` rows are a basis (`Valid.spans`), the deterministic scratch row really is `± Z_a`
(`scratch_eq`), a repeated measurement agrees with itself (`measure_twice`), a Bell pair's outcomes agree (`bell`),
the outcomes are right about the state (`Tracks.deterministic`, `Tracks.random`, `random_equal`), the Fourier
transform above, and the costs and depths above.

## Changes from the handoff

* **Theorems 8 and 9 hold for every `n`**, not only 1 and 2. The matrices are products over the qubits, so the
  general case costs the same finite checks.
* **`H` is checked without its `1/√2`.** Over the Gaussian integers `U P = P' U` is exact and finite. The factor
  enters once, in `Gate.matC`.
* **Two types for Paulis.** `Pauli n` has phases in `ZMod 4` and is a group; `Row n` has the one sign bit the kernels
  store. With only a sign bit, the product of two anticommuting rows does not exist, so theorems 3 and 5 are stated
  on `Pauli n` and carried to commuting rows.
* **"Never odd for valid rows" is false on one row**, the pivot's own destabilizer, as described above.
* **`CZ` and `CNOT` ask for different qubits**, in the type. The diagonal layer does not.

## Not proved

* The kernels as compiled. `Packed.lean` and `Columns.lean` are about functions from old buffers to new ones. That the
  shaders are the same functions, and that an in-place update reads before it writes, is tested and not proved.
* The cost of the packed kernels. `Cost.lean` counts bits, not words.
* That the cost model's primitives are primitive. `andB`, `xorB` and `notB` are charged one operation each by
  definition; nothing stops a compound expression being written as an argument, and no theorem forbids it.
* Any lower bound. `t_not_pauli` says `T` has no rule *in this representation*; it is not a statement about
  classical simulation in general, and nothing here says any problem needs more than polynomial time.
  `qft4_not_clifford` is the same kind of statement: no row rule in this representation. It is proved in the
  form `U · P = Q · U` that a row rule takes, and `qft4` is not proved unitary — nothing rests on that, since
  no `Q` exists for any scaling of the matrix.
* The Bell-pair numbers in `Integral.lean`. They are evaluated, not proved: `#eval` prints them, and `decide` will not
  close them, the kernel refusing to reduce a sum over `Fin n → ZMod 2`. Everything stated as a theorem there is about
  every circuit, so nothing rests on those four lines.
* That a trajectory exists from every start. `energy_flow` is about any trajectory there is (`Flows`).
* That the dynamics finds a ground state, pinned or not.
* That the strings in `Hydrogen.lean` and the `H4` files are the molecules: the integrals and the Jordan–Wigner map are not formalized.
  The coefficients come from `tools/H2Terms.java` and `tools/HChainCert.java`, rounded, and no theorem bounds what the rounding or the
  minimal basis costs. The names of the levels are readings of the bits.

## Open questions

* **`H` in the oscillator picture.** The tableau handles `H` exactly, but the phase machine still has no "both 0 and
  1" core state. How does one core hold two branches, so that `CZ`'s pair phase differs between them?
* **`T` and the quarter-turn lattice.** `T` falls off the lattice (`t_not_pauli`). What does the architecture do with
  a phase between lattice points? Cost grows with the `T` count rather than stopping: the stabilizer rank of `t`
  magic states is about `2^(0.23t)` (Bravyi–Gosset), polynomial in `n`. Even that exponential is conjectured.
  The particle sketch proposes an answer: a phase between lattice points is a pair `w/w̄` with `w` a Gaussian prime,
  exact but never closing, and its scale-5 tick is a Pauli times the V gate (AlgebraicPhysics `docs/particles.md` §3d,
  `tick5_not_clifford`, `tick5_never_closes`).
* **The `ZMod (2^n)` QFT, if it is ever wanted.** It needs no new kernel either: `T` by magic-state injection is
  prepare, `CNOT`, measure, conditional `S`, and an adaptive conditional Clifford correction is already proved
  end to end (`born_eq_machine`). Coppersmith truncation leaves the bulk of the rotation ladder at `CZ` and `S`,
  which are Clifford, so the non-Clifford count is `O(n log n)` rather than `O(n²)`. What is open is the budget,
  not the code. The qudit picture, where `QFT_d` *is* Clifford for the `ZMod d` Weyl–Heisenberg group, only moves
  the hardness: those qudit Paulis are not qubit Paulis, and controlled multiplication is not Clifford there either.
* **Larger molecules.** One H₄ file takes the kernel about a minute and a half on its own, several in a full build. H₆ has
  some 170 times as many pairs of states to check, with longer columns and more strings, so the same check would take
  hours. It needs blocks cut further, by total spin for instance, or a check that is not over all pairs.
* **The role of the Kuramoto dynamics.** Only past Clifford, or also as a hardware realization of the Clifford layer?
  With `ω = 0` every bit string is stationary, so fixed links hold a bit string but do not compute with it
  (`field_ofBits`).
* **The pinning schedule.** Between `s = 0`, where the ground state can leave the bits, and `s ≥ 2κ`, where every bit
  string is a trap, is there a schedule with a guarantee?
* **The layout of the random measurement.** It is the slowest kernel at 10,000 qubits. Does storing the columns word
  first, so that one invocation's data lies together, make it faster without costing the gates more?

## Log

* **2026-12-15.** Handoff received. Milestones 1 to 3 and theorem 13 proved, with the state semantics added.
* **2026-12-15.** Cost and depth bounds added: a gate is `O(n)` and `O(1)` deep, a measurement `O(n²)`, and the
  deterministic product `O(log n)` deep (`Cost.lean`).
* **2026-12-15.** The oscillator picture added (`Kuramoto.lean`), with a pinning term: the energy descends, on bits it
  is Ising's, and pinning at `2κ` puts an Ising ground state at the bottom of the phases too.
* **2026-12-15.** The packed layout proved (`Packed.lean`): gates, pivot search, both measurements and whole circuits
  on 32-bit words. The random measurement turned out to need no row-major copy.
* **2026-12-15.** `CZ` derived from `CNOT` and `H`: on rows (`H_CNOT_H`), over `ℤ[i]` with a factor `2`
  (`hMat_cnot_hMat`), and as unitaries (`matC_H_CNOT_H`).
* **2026-12-15.** The tableau proved against the full state vector (`Hilbert.lean`): the same distribution for every
  adaptive circuit, and the same final state up to a scalar. That a tableau determines its state is no longer open.
* **2026-12-15.** The Fourier transform placed (`Fourier.lean`): over `(ZMod 2)^n` it is the `H` layer, on the tableau
  the `x`/`z` swap, it carries stabilizer states to stabilizer states, and the modes are read off the rows. Over
  `ZMod 4` the QFT has no row rule, so the boundary is proved rather than assumed.
* **2026-12-15.** The Fourier transform costed and its complementarity proved: every entry has the same modulus, so
  the two bases are mutually unbiased, lengths are kept, and the layer is `2n` bit operations a row, all of it the
  parity of the `Y` mask (`hAllProg`).
* **2026-12-15.** Eigenvalues (`Spectrum.lean`, `Hydrogen.lean`): gates and tapering keep the spectrum, a residual gives an
  error bar, and H₂ in a minimal basis is solved, all sixteen levels in closed form.
* **2026-12-15.** H₄ certified at two spacings (`Certificate.lean`): the ground level to a microhartree, and the gap above it.
* **2026-12-15.** The simulator made integral (`Integral.lean`): amplitudes in `ℤ[i]`, the scale of a run as one
  natural number, and Born's rule as an unreduced pair of naturals. The two quotients `Hilbert.lean` applies are both
  deferrable to the last step; the one that stops `T` is not a quotient at all.
* **2026-12-16.** The kernels written in SupirVast (`kernels/`), gates and both measurements, and tested on the GPU against
  the row rules and the state vector. The row-major or transpose question is closed by doing neither: the deterministic
  measurement reads running parities down each column, proved in `Columns.lean` (`detW_eq`, `runC_correct`). Stim is
  still to come.
* **2026-12-20.** A new research direction: [distinction, rotors and Bell correlations](rotors-and-bell.md). It
  replaces the earlier Bell theory and carries over none of its assumptions.
* **2026-12-20.** The rotor direction proved, `Rotors.lean`: the middle drops out in any Clifford algebra, the rotor
  probability is quantum mechanics for photon pairs and for spin-1/2, CHSH reaches `2√2` and no more while local models
  stop at `2`, and three records give GHZ with Mermin's products certain.
* **2026-12-20.** What a click is: one end's click read from its own record fixes the gauge, the other end's is set
  when the records meet; the rule is forced by consistency under mixing (`born_of_mixture`), and a deterministic
  meeting reproduces the cosine with no draw but the source (`RotorBellBench`, models D and E).
* **2026-12-20.** A deterministic meeting for GHZ: two of three clicks read locally, one per gauge sign, the fact set
  by comparing and the third click following; Mermin certain for every emission and any two clicks even given the fact
  (`Rotors.lean`, now 112 theorems), and the quantum joint distribution at the eight settings run (`tools/GhzMeetBench.java`).
* **2026-12-20.** GHZ with settings out of the plane: the photons are the state's symmetries, the meeting reads the
  whole distribution from the records, two clicks are Malus's law against their own records and the product is set
  by the rotor rule against the steered direction; the plane meeting is the case z = 0 (`Rotors.lean`, now 127
  theorems; `tools/GhzSphereBench.java`, eight settings).
* **2026-12-20.** n records: all ends but one are read locally by Malus's law against their own records and the last
  is set at the meeting by the rotor rule against the steered direction, exactly quantum for GHZ on n records; Mermin's
  polynomial reaches 2ⁿ⁻¹ against at most 2^(n/2) for local values (`Rotors.lean`, now 140 theorems;
  `tools/GhzNBench.java`, n = 2 to 8).
* **2026-12-20.** What local means here: the rotor model meets no signalling, relativistic causality and setting
  independence, and fails Bell's factorization only for results located at the detectors; the relation is an event at
  the meeting of the records, in the common future of the detections, so the model is local by the light-cone
  standard ([rotors-and-bell.md](rotors-and-bell.md)).
* **2026-12-20.** A result at one end, off the plane: the statistics are a branch part, local facts that factorize
  given the branch, plus a plane relation of all the ends that no proper set of ends sees and whose sign at one end is
  a gauge; the set end reads the branch through the others (`Rotors.lean`, now 147 theorems; `GhzNBench`, Part 4).
* **2026-12-20.** The meeting is the comparison: a correlation is in neither list and exists only when the records
  are brought together, so the meeting is the ordinary comparison of records in the common future of the detections;
  it carries the correlation because each click is definite only in its own convention. The null zigzag through the
  source is kept only as the reading forced on clicks that are absolute facts ([rotors-and-bell.md](rotors-and-bell.md)).
* **2026-12-20.** W states: their relations are of pairs, and their only local symmetry is a common rotation. So the
  photon cannot carry which end holds the 1, two ends cannot both be read locally, and the meeting reads one end and
  sets two. The result is exactly quantum, with Mermin's sum at 3.046 (`Rotors.lean`, now 157 theorems;
  `tools/WStateBench.java`).
* **2026-12-20.** The meeting's linearity, reduced: a measurement that changes nothing at the other end is balanced in
  the algebra, and asking the statistics there to be unchanged too forces the rotor rule on unit relations, with no
  linearity, no non-unit relations and no continuity assumed (`born_of_steering`; `Rotors.lean`, now 162 theorems).
  Open: three-outcome measurements as rotor readings, which the derivation uses
  ([rotors-and-bell.md](rotors-and-bell.md)).
* **2026-12-20.** Measurements with more outcomes as readings of the record: Malus's law against each direction,
  weighted, is a probability exactly when the measurement is balanced, as the quantum effects add to the identity
  exactly then. No signalling becomes the gauge of which end is local (corrected below), and that forces the rotor rule
  (`born_of_local_list`); with it the meeting is the quantum measurement outcome by outcome (`meet_quantum`; `Rotors.lean`,
  now 173 theorems). Open: the gauge itself for three outcomes, checked by no bench yet.
* **2026-12-20.** The three-outcome meeting run from either end (`tools/MultiOutcomeBench.java`): with the rotor rule
  the two ends agree with each other and with quantum mechanics to sampling noise, 0.0034 at worst; with the rule
  linear in the angle they agree for two outcomes but part for three, and Bob's list moves from 0.499 to 0.556 when
  Alice switches to the trine. Distributions only: no pair-by-pair coupling for three outcomes yet
  ([rotors-and-bell.md](rotors-and-bell.md)).
* **2026-12-20.** A deterministic three-outcome meeting, and a correction. Read at its own end by arcs of its record's
  gauge-invariant angle, with Bob set by the photon's phase within the arc, the three-outcome result matches quantum
  mechanics and the pair is unchanged by p → −p for every photon. Set at the meeting instead, with Bob local, it
  matches in distribution but the pair changes under the gauge for every photon. So for three outcomes which end is
  local is not a gauge (corrected below), and the entry above overstated: `born_of_gauge`, renamed `born_of_local_list`, asks no
  signalling rather than deriving it. Open: what makes Bob's list local when the far measurement has three outcomes,
  and a natural local reading for three outcomes (`tools/MultiOutcomeBench.java`, part 3).
* **2026-12-20.** What makes Bob's list local. A reading of one photon must add to 1 whatever the photon; asked of
  every balanced measurement, that forces Malus's law (`born_of_local_total`). The middle drops out, so a set end reads
  the far outcome by the same rule, and Bob's list is then the same for every balanced measurement at Alice
  (`no_signal_of_local_total`): no signalling derived, from one end and one rule. And the entry above was wrong in turn:
  Bob read by his record's gauge-invariant angle, not its sign, can be the local end, gauge invariant pair by pair
  (`set_end_total`; bench part 3, model U). What differs from two outcomes is pair-by-pair agreement of the two
  readings, 0% to 55%. Open: why a set end reads the steered relation by the photon rule (`Rotors.lean`, now 176
  theorems).
* **2026-12-20.** Why the set end reads by the photon rule: it is not told to. It must give some outcome for every
  direction it can be steered to, and the steered directions are every unit vector, so its rule meets the same
  totality as a photon reading, which has one solution (`total_reading_unique`); Bob's list is local from the set
  end's totality alone (`no_signal_of_set_total`). Left under the rule and no signalling: noncontextuality, that an
  outcome's probability depends only on its own weight and direction (`Rotors.lean`, now 180 theorems).
* **2026-12-20.** Noncontextuality comes from a coin, not from the algebra. A reading built from the algebra can see
  the rest of the list through its second moment Q = Σ t_l a_l². Such a reading is total, nonnegative, the rotor rule
  on every polarizer and consistent when an outcome is split, yet it reads one outcome differently on two lists (bench
  part 5). A coin choosing between devices is a device of the mixed list, reading as the chosen one scaled. A device is
  nothing but its list, so equal entries read alike. From those two, every outcome reads the same on every list
  (`noncontextual`), linearly in its weight (`reading_form`), and with totality the rotor rule follows
  (`born_of_mixing`). Left: that a device is nothing but its list (`Rotors.lean`, now 186 theorems).
* **2026-12-20.** Why a device is its list, split in two. Label-blindness is the meeting principle: a reading that sees
  only the weighted records, which carry no labels, is label-blind and relational (`labelBlind_of_records`,
  `relational_of_records`). Consistency with coins is not: a reading from records that sees the list's second moment is
  total, nonnegative and the rotor rule on polarizers, yet a coin between two polarizers reads it 1/16 off
  (`ctx_not_mix`); the rotor reading is consistent (`rotor_mix`). It only matters beyond polarizers: coins of
  polarizers have third moment 0 and the trine 1 (`trine_not_polarCoin`), and on coins of polarizers any complementary
  rule is total (`polarCoin_total`). Open: why a device built from interfering paths reads as the coin of its list
  (`Rotors.lean`, now 201 theorems).
* **2026-12-20.** Polarization and path together. The photon on two polarization modes, devices as orthonormal rows
  over polarization and empty paths, each detector reading its own amplitude with sign a gauge. Totality on three modes
  and with an empty path forces the square (`path_born`), with no continuity. A detector then reads its list entry
  alone, whatever its row holds on the paths (`path_reads_entry`, `path_noncontextual`), which is the rotor reading
  (`path_rotor`); a coin is a beam splitter scaling readings (`path_coin`); rows exist exactly for balanced lists
  (`frame_iff_balanced`); the trine is three orthonormal rows on one extra path (`trine_path_reading`). The plane's
  last assumptions follow. Open: detector locality from the rotor algebra, and Naimark's completion in Lean
  (`Rotors.lean`, now 213 theorems).
* **2026-12-20.** Three settings per end, Bell's first argument in Mermin's form: polarizers at 0°, 60° and 120° at
  both ends. Any local model whose equal settings always agree agrees at least a third of the time at different
  settings (`local_three_ge`, `local_three_agree`). Agreement at equal settings forces ±1 results, so the cards are
  derived, not assumed. The relation gives cos² 60° = 1/4 (`trio_corr`, `trio_agree`), so no local model gives it
  (`no_local_three`) (`Rotors.lean`, now 221 theorems).
* **2026-12-20.** Two photons, each with paths. A detector's amplitude is the scalar part of its record (`amp_row`),
  and the pair's amplitude the scalar part of the compared records, so the middle drops out with paths and nothing on
  them reaches the pair (`pair_middle`). The square is forced as for one photon (`pair_born`), the pair reads the
  plane's meeting t s (1 + ⟨a b⟩₀) (`pair_rotor`, `pair_meet`) with both ends noncontextual, and Alice's list is her
  own whatever Bob's device (`pair_marginal`). At a beam splitter the two unlabelled histories add, and the coincidence
  is τ⁴ + ρ⁴ − 2sτ²ρ²⟨ḡ h⟩₀² (`hom_coinc`, against `hom_labelled`), total for either sign (`hom_total`); at a balanced
  splitter identical photons never part, Hong–Ou–Mandel (`hom_dip`). Open: the swap sign s is taken, and that a
  detector reads only its own amplitude is still assumed (`Rotors.lean`, now 239 theorems).
* **2026-12-20.** The delayed-choice eraser. The signal-idler pair is the Bell pair on paths (`eraser_pair`). The
  signal alone is flat whatever device the idler meets, and whenever (`eraser_signal`); sorted by the idler's records it
  reads (|α|² + |β|² + 2s⟨e ᾱ β⟩₀)/4 (`eraser_sorted`), flat for which path (`eraser_which_path`) and a fringe and its
  complement for (a ± b)/√2 (`eraser_fringe`). No time order enters: the fringe is in the comparison, not the signal's
  records. Taken: complex rows with the rule |z|² (`Rotors.lean`, now 244 theorems).
* **2026-12-20.** The complex rule derived. Only relative phase exists, so a reading of one amplitude is blind to
  phase; the sign gauge is the phase −1. A rule that is the path rule on real amplitudes, nonnegative and blind to
  phase is |z|² (`complex_born`): a phase takes any amplitude to its size. No totality on complex states is assumed.
  The eraser's rule follows (`eraser_born`). Left: that a phase between paths is a complex number at all
  (`Rotors.lean`, now 247 theorems).
* **2026-12-20.** Phase as real modes. With two real modes per path, a complex amplitude is two real ones
  (`amp_two_modes`), complex devices are real devices (`orthogonal_two_modes`), and a phase is a rotation of the
  path's plane. A detector clicking for either mode of its path reads |z|² by the real rule alone
  (`two_modes_born`), and blindness to phase is derived (`two_modes_phase`, `eraser_two_modes`). Left: why a path has a
  plane (`Rotors.lean`, now 253 theorems).
* **2026-12-20.** Aharonov–Bohm, in its own file. A potential is a set of link relations, each site with its own
  reference. Along a path the interior references cancel (`transport_regauge`), so every open arm is pure gauge
  (`open_pure_gauge`) and a loop carries one gauge-invariant number (`loop_pure_iff`). The detector reads the two arms
  added, ⟨R⟩₀² of the loop Q̄ P (`ab_fringe`), gauge invariant (`ab_gauge`), and both arms are pure gauge together
  exactly when the loop is 1 (`ab_arms_pure_iff`). Left: the loop as enclosed flux (`AharonovBohm.lean`, 11 theorems).

## Sources

* Aaronson and Gottesman, ["Improved simulation of stabilizer circuits"](https://arxiv.org/abs/quant-ph/0406196)
  (2004): the tableau, `rowsum` and `g`, and the `⊕L`-completeness behind the depth bound.
* [Stim](https://github.com/quantumlib/Stim), Craig Gidney: the simulator to validate against.
* Bravyi and Gosset, ["Improved classical simulation of quantum circuits dominated by Clifford
  gates"](https://arxiv.org/abs/1601.07601) (2016): the cost of adding `T`.
* Bravyi, Gambetta, Mezzacapo and Temme, ["Tapering off qubits to simulate fermionic
  Hamiltonians"](https://arxiv.org/abs/1701.08213) (2017).
* [CAFQA](https://arxiv.org/abs/2202.12924) (2022): the search over stabilizer states for molecules.
