# CliffordMachine

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

**Start here:** [The Clifford machine: design and progress](docs/machine.md), the living design document. It has the
specification the kernels follow, the state of every milestone, and the theorem behind each rule.

**New to this?** [A better representation than the Hilbert vector](docs/representation.md) is a note for readers from
outside the project: why a tableau can replace the state vector for these circuits, with a table of the memory each needs and links to the proofs.

**New direction (2026-12-20):** [Clifford machines: distinction, rotors and Bell correlations](docs/rotors-and-bell.md).
An entangled pair is one rotor, a relation; the correlation is that rotor's scalar part squared. It starts fresh and
takes nothing from the earlier `BellCorrelations` experiment, which it replaces as the working theory. What is proved
of it is in `Rotors.lean`.

## Question

Can a machine on ordinary silicon copy both the shape and the algebra of a quantum computer? The first step is the
part known to be possible: Clifford gates and `Z` measurement, simulated exactly with a stabilizer tableau. This
library proves the tableau's rules, and the kernels in [`kernels/`](kernels) follow them.

## Status

Last change 2026-12-28.

**Proved**, for every number of qubits: the Pauli encoding and its phases; the row rules of `H`, `S`, `X`, `Y`, `Z`,
`CZ` and `CNOT`, against their matrices; that `CZ` is `CNOT` between two `H` on the target; that the diagonal layer commutes; `rowsum`; the tableau's invariants through
every circuit; that the deterministic measurement is a product in any order; that measured outcomes are right about
the state, with a fair coin in the random case; `CZ` as an Ising coupling; and that `T` has no row rule.

**Proved against the full state vector**: a naive simulator that keeps all `2ⁿ` amplitudes and measures by Born's rule gives
every list of outcomes the same probability as the tableau with fair coins, for every circuit of these gates and
measurements from `|0…0⟩`, adaptive ones included. The final tableau fixes the final vector up to a scalar.

**Proved without leaving the integers**: that simulator needs neither `ℝ` nor division. The amplitudes stay Gaussian
integers, a gate multiplies by its exact matrix, and the whole scale of a run is one natural number beside the vector,
so the complex amplitudes are recovered from integer data and one `√escale`. Born's rule is then a pair of natural
numbers that is never reduced, and the real probability is its first coordinate over its second. The ratio is applied
once, at the end, and lands in `ℝ`; `born` is `noncomputable`, the integral version is not.

**Proved about the Fourier transform**: over `(ZMod 2)ⁿ` it is already in the gate set. The product of the `n`
unitaries `H a` is the matrix `(−1)^(c·b)/√2ⁿ`; on the tableau the layer is the swap of the `x` and `z` columns with
the `Y` count XORed into the sign, so the transform of a stabilizer state is a stabilizer state and its modes are
read off the tableau: a stabilizer with no `z` bits kills every Fourier amplitude off the hyperplane its `x` column
names, with no state vector consulted. The other Fourier transform cannot follow: over `ZMod 4` the QFT already has
no row rule, by the same kind of argument that puts `T` off the quarter-turn lattice. Every entry of the transform has
the same modulus, so the `Z` and Fourier bases are mutually unbiased and lengths are kept; and the whole layer costs
`2n` bit operations a row, all of it one parity, since the swap of the columns is rewiring.

**Proved about eigenvalues**: a gate keeps the spectrum of a Hamiltonian, and a qubit that no term flips can be removed, the
spectrum being that of the two smaller Hamiltonians together. Some eigenvalue always lies within the residual of a trial
state. H₂ in a minimal basis is solved this way: all sixteen levels in closed form at every bond length, from its eight
coefficients, which are taken as given. H₄ is too large for that, and its lowest two levels are bounded by certificates checked in the kernel:
the ground level to a microhartree and the gap above it, near equilibrium and pulled apart.

**Proved about cost**, in a counted model of bit operations: a gate is `O(n)` and `O(1)` deep, one `rowsum` is
`O(n)`, a measurement is `O(n²)`, and the deterministic measurement can be taken `⌈log₂ n⌉` rounds deep rather than
`n`. With correctness that is Gottesman–Knill for this algorithm, and the depth bound is the shape of its
`⊕L ⊆ NC²` completeness.

**Proved about the packed layout**: the gates, the pivot search and both cases of measurement, written on 32-bit words
in columns, compute the row rules for every `n`, through every circuit. Neither kind of measurement has to copy rows out
of the columns.

**Built and tested, not proved**: the kernels themselves, in SupirVast. They agree with the row rules and with the
full state vector on random circuits, on the GPU and on the CPU. They have not been compared with Stim.

**Proved about the oscillator picture**: Kuramoto dynamics with symmetric links descends an energy, which on bits is
Ising's. Without a pinning term its minimum can lie below every bit string. With pinning at twice the link strength an
Ising ground state is a ground state of the phases, but every bit string is then a local minimum. No local readout of
hidden phases gives Bell's cosine.

**Proved about rotors and Bell correlations** (the new direction, `Rotors.lean` and `AharonovBohm.lean`, 2026-12-20):
in any Clifford algebra the photon drops out of the comparison, `(ap)(pb) = ab`, so each record alone is random, the
comparison depends on the settings alone, and one end's sign is a gauge. The probability of matching is the rotor's
scalar part squared: Malus's law, the correlation `cos 2(α − β)`, CHSH up to `2√2` and no more, against `2` for every
local model, and Mermin's three settings at `1/4` against local agreement of at least `1/3`. The rule is forced by
consistency under mixing and by steering that cannot signal, without assuming linearity, and it holds for
measurements of any number of outcomes. GHZ comes out on any number of records with a deterministic meeting, in and
out of the plane, and W states with one end local and two set at the meeting. With polarization and path together the
same meeting gives Hong–Ou–Mandel, the delayed-choice eraser, and the complex rule `|z|²` from the real one. The
Aharonov–Bohm phase is the same kind of fact: a potential is a set of link relations, each arm alone is pure gauge,
and the detector reads the rotor rule of the loop between the arms. The interpretation and the runs are in
[docs/rotors-and-bell.md](docs/rotors-and-bell.md).

**Proved about three outcomes** (`ThreeOutcomes.lean`, 2026-12-28): two pairs of distinctions, with `c g + s h = 1` certain on the
second, give a measurement with three outcomes, from the questions `c g − s a h` and `b g`. It is proved in any algebra over a field
of characteristic zero, so fractions are enough. These measurements alone force the squared rule: if the correlation depends only on
the angle, equal settings agree, and *some* frequencies of the outcomes keep the far list even at every setting, the correlation is
the cosine (`rule_of_outcomes`). `born_of_steering` asks this of every balanced measurement with its weights given; here the weights
are not given. Taken: the second pair, its certain relation, and every mixture `(c, s)`.

**Proved about fractions** (`Fractions.lean`, 2026-12-28): the same rule from fractions only. If for every fraction `c` from `0` to `1` some
frequencies keep the far list even at the fractional angles, the correlation is the cosine at every fractional angle (`fractions_enough`).
Any difference from the cosine would double each time the angle does (`same_signs`). To reach every `c`, the second pair becomes `g` and up to four
distinctions perpendicular to it and to each other (`four_fractions`, `mixture`), which three ports hold (`five_perpendicular`).

**Open:** whether the dynamics finds a ground state, the kernels' validation against Stim and their scaling, and how the oscillator picture holds `H` and `T`. They are listed
in [docs/machine.md](docs/machine.md). The rotor direction's open questions, among them the loop's transport as the
enclosed flux, are at the end of [docs/rotors-and-bell.md](docs/rotors-and-bell.md).

## From CottLean

Nothing is imported. The library departs from the specification in its carrier: values here are bits in `ZMod 2` with
phases in `ZMod 4`, not unquotiented pairs, because that is what the kernels store. It shares one habit with it:
`H` is kept as an integer matrix with its scale `2` apart, and the quotient by `√2` is taken last, by name
(`Gate.matC`).

## Files

| file | contents |
|---|---|
| `Pauli.lean` | one qubit as two bits; `g`, its masks and popcount form; the symplectic product; the Pauli group with phases in `ZMod 4`; rows with one sign bit, `rowsum`'s product and when it is defined; order-free reduction |
| `Gates.lean` | the gates as row updates; homomorphisms, symplectic; orders; the diagonal layer is abelian |
| `Tableau.lean` | the tableau, its invariants, and the rows as a basis; `rowsum` in parallel; both cases of measurement; whole circuits; a Bell pair |
| `Packed.lean` | the kernels on 32-bit words: gates, pivot search, the bit-sliced random measurement, row-major `rowsum`, whole circuits |
| `Columns.lean` | the deterministic measurement on the columns, by running parities, and whole circuits with it: what the kernels implement |
| `Matrices.lean` | Pauli strings and gates as matrices over `ℤ[i]`, the rules checked against them, and the unitaries over `ℂ` |
| `States.lean` | what a tableau says about a state; gates and measurements are right about it; the random outcome is fair |
| `Hilbert.lean` | the naive `2ⁿ`-amplitude simulator and the tableau: the same distribution for every adaptive circuit, counted on the runs of `run` and `runW`, and the same final state up to a scalar |
| `Integral.lean` | the same simulator over `ℤ[i]`: the scale of a run as one natural number, and Born's rule as an unreduced pair of naturals whose ratio is the probability |
| `Phases.lean` | `CZ` as an Ising coupling; the link phase; `T` leaves the quarter-turn lattice |
| `Fourier.lean` | the Walsh–Hadamard transform: the `H` layer is it, on rows it is the `x`/`z` swap, it carries stabilizer states to stabilizer states, and the modes are read off the tableau; the two bases are mutually unbiased and lengths are kept; the layer costs `2n` a row; the `ZMod 4` QFT has no row rule |
| `Spectrum.lean` | Hamiltonians as lists of rows with coefficients: gates and tapering keep the characteristic polynomial; the residual as an error bar |
| `Hydrogen.lean` | H₂ in a minimal basis: eight one-qubit blocks, the sixteen levels, the ground state at 1.4 and 5 bohr and the triplet just above it at 5 |
| `Certificate.lean` | lowest levels by certificate: `H − λ = GᵀG + E` in whole numbers, sound by Gershgorin; a lift for the second level; a trial vector for the upper bound |
| `H4Near.lean`, `H4Far.lean` | the certificates for four hydrogen atoms at 1.8 and 4.5 bohr, generated data, and their `levels` |
| `Kuramoto.lean` | the oscillator picture: the energy and its descent, locking, bits as Ising spins, the frustrated triangle, pinning, and the bound on a local readout |
| `Cost.lean` | elementary bit operations counted: a gate is `O(n)` and `O(1)` deep, a `rowsum` `O(n)`, a measurement `O(n²)`; the deterministic product in `⌈log₂ n⌉` rounds |
| `Rotors.lean` | the rotor direction proved: the middle drops out in any Clifford algebra, the gauge, the rotor probability and Malus's law, `R R = M`, CHSH `2√2` and no more, local models at `2`, three settings per end with local agreement at least `1/3` against the relation's `1/4`, the rule forced by consistency under mixing and, without assuming linearity, by steering that cannot signal, with measurements of any number of outcomes as readings of the record, no signalling from totality at either end, noncontextuality from a coin choosing between devices, label-blindness from records and coin consistency as what picks the rule beyond polarizers, polarization and path together with the rule, noncontextuality and coins derived from detectors that read their own amplitude, two photons each with paths with the middle dropping out and Hong–Ou–Mandel at a beam splitter, the delayed-choice eraser as the pair on paths, the complex rule |z|² from the real one, with a path's phase a rotation of two real modes, the match with the quantum prediction, GHZ from three records with a deterministic meeting, in and out of the plane, and on n records with Mermin's polynomial, what a result at one end carries, W states, and spin-1/2 on quaternions |
| `AharonovBohm.lean` | the potential as link relations: site references cancel in the middle, each arm alone is pure gauge, a loop carries one gauge-invariant number, and the detector reads the rotor rule of the loop between the two arms |
| `ThreeOutcomes.lean` | a measurement with three outcomes from two pairs of distinctions, and the squared rule from these measurements alone, with the frequencies of the outcomes not assumed |
| `Fractions.lean` | the squared rule from three-outcome measurements with fractions only, and those measurements for every fraction |
| `docs/rotors-and-bell.md` | the new research direction: distinctions as vectors, a photon pair as one rotor, the correlation as its scalar part squared |
| `kernels/` | not in the library: the kernels in SupirVast, the machine that runs circuits on them, and their tests |
| `../tools/RotorBellBench.java` | not in the library: the rotor picture of Bell correlations run with detectors that see only their own setting and a comparison that sees only the two records; against two models that write each bit locally; and a deterministic meeting, one click read locally and the joint fact set from both records, with no draw but the source |
| `../tools/GhzMeetBench.java` | not in the library: the deterministic meeting for three records (GHZ), two clicks read locally and the fact set by comparing, against the quantum joint distribution, Mermin's settings and the gauge |
| `../tools/GhzSphereBench.java` | not in the library: GHZ with settings anywhere on the sphere, the photons as the state's symmetries, two clicks by Malus's law against their own records and the product set at the meeting, against quantum mechanics computed from spinor amplitudes |
| `../tools/GhzNBench.java` | not in the library: GHZ on n records, n = 2 to 8, all ends but one read locally and the last set at the meeting, against quantum mechanics, with Mermin's polynomial and the all-local bound, and what one end's result carries off the plane |
| `../tools/WStateBench.java` | not in the library: W states, one end read locally and two set at the meeting against quantum mechanics, the axis argument against two local ends, Mermin's sum, and an LP search for Bell inequalities broken by a pair |
| `../tools/MultiOutcomeBench.java` | not in the library: measurements with two, three and more outcomes in the meeting, Alice local or Bob local, with the rotor rule and the rule linear in the angle, against quantum mechanics computed from effects on `Φ⁺`, and deterministic meetings under the gauge |
| `../tools/H2Terms.java` | not in the library: computes the eight coefficients of H₂ from its integrals, and compares the levels with a numerical diagonalization |
| `../tools/HChainCert.java` | not in the library: finds and writes the certificates for a chain of hydrogen atoms |

## Building

```
lake build CliffordMachine
```

The kernels need JDK 25 and the stack's Maven artifacts; the GPU tests skip without a Vulkan device:

```
cd CliffordMachine/kernels
mvn test
```
