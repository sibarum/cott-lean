# cott-lean

[![Build and check axioms](https://github.com/sibarum/cott-lean/actions/workflows/build.yml/badge.svg)](https://github.com/sibarum/cott-lean/actions/workflows/build.yml)

A Lean 4 formalization of **traction**, the number model of [cott-engine](../cott-engine). This repository is
the specification: the engine implements what is proved here and cites it by name.

A traction is an **unquotiented pair** `T(p, q)`. Nothing is reduced. `T(1,2)` and `T(2,4)` are different
values, `q = 0` is allowed, and `0/0` is a value like any other. The pair is the ground truth, and every
number it stands for is a reading of it. There are six:

```
C(p,q) = q + i·p             as a complex number
D(p,q) = q − p               as a difference
S(p,q) = p + q               as a sum
Q(p,q) = p / q               as a ratio
P(p,q) = p · q               as a product
L(p,q) = (log_b N, turn)     as a logarithm: a scale in any base b, and a turn     N = p² + q²
```

None of them needs π. The base of `L` is chosen only when converting, and its turn is the direction as a
fraction of a whole turn. Radians, `e^(iθ)` and every relation that needs π are kept apart, in a bridge
to classical trigonometry.

The readings are not independent. They all follow from the definitions, and
[The pair and its readings](docs/readings.md) proves how they relate. On that one set of pairs,
traction defines several arithmetics at once. Each of them is the arithmetic of one or more readings: `⊕`
adds `C`, `⊗` multiplies it and adds `L`, `*` multiplies `Q`, and `+` adds `Q`. The design goal is a
runtime in which a value can be read under any of them, and moving between them is always an explicit
conversion. This repository proves what each arithmetic is, which laws it keeps, and where it loses
information.

Every theorem holds for every pair; none is checked on a sample. Every declaration is machine-checked to
use only Lean's standard axioms, in CI (see [Checking the axioms](#checking-the-axioms)).

## Documentation

This page is the overview. The proofs are described in full, with every theorem named, in `docs/`. If the
symbols are new, start with [Reading the notation](#reading-the-notation), then read
[What it shows](#what-it-shows), and then go to whichever topic you need below.

| page | what it covers |
|---|---|
| [The pair and its readings](docs/readings.md) | the six readings `C`, `D`, `S`, `Q`, `P`, `L` and how they relate; logarithms and bases without π; each reading as an algebra on the pairs; coherence, interference and the hidden channels of `Q` and `D` |
| [Zero, cancellation and roots](docs/zero.md) | `Z(p, q) = p·0^q`, its logarithm `E` and `B = log_p q`; the residual `x − x = 0·x` of an exact cancellation; `X(p, q) = p·√q` |
| [The rings on one carrier](docs/rings.md) | every quadratic ring as one product beside `⊕`; products as Möbius transformations; where classical formulas collapse; loss and recovery |
| [Angles and the mediant](docs/angles.md) | the angle is the ray; the spin cover; the winding count; dialing a turn; rational trigonometry; the mediant tree |
| [The tower](docs/tower.md) | why division needs pairs of pairs; exact inverses one level up; ℚ(i) built two ways; the bicomplex numbers |
| [Laws, hardware and the literature](docs/laws.md) | registers; common meadows and fracpairs; the model's laws stated exactly; the law atlas |
| [Not covered](docs/not-covered.md) | what is not yet proved, or stated in prose only |
| [Files](docs/files.md) | every module of `CottLean` |
| [Experiments](docs/experiments.md) | how an experiment library is laid out beside the specification |

The experiment [`AlgebraicPhysics`](AlgebraicPhysics/README.md) has its own pages:
[Where 3(B − L) comes from](AlgebraicPhysics/docs/charges.md) and
[Tessarines, spinors and spacetime](AlgebraicPhysics/docs/tessarines.md), the walk-throughs of its results;
the [hypothesis document](AlgebraicPhysics/docs/hypothesis.md); [Particles on the lattice](AlgebraicPhysics/docs/particles.md), the particle sketch, with its
[probes](AlgebraicPhysics/docs/particle-probes.md);
[The step is units; particles are readings](AlgebraicPhysics/docs/units-and-readings.md), which holds the ledger of
unforced bits and the walks on `ℤ[ζ₁₂]`; and [The baseline](AlgebraicPhysics/docs/baseline.md), known physics on
qubits as a ladder of quantum walks. The experiment
[`BellCorrelations`](BellCorrelations/README.md) keeps its results apart from its interpretation, which is in a
[working note](BellCorrelations/docs/bell-correlations.md), now kept as history. The experiment [`CliffordMachine`](CliffordMachine/README.md) has its
[living design document](CliffordMachine/docs/machine.md),
[Memory: tableau vs. state vector](CliffordMachine/docs/representation.md), and the new direction that replaces
`BellCorrelations` as the working theory,
[Clifford machines: distinction, rotors and Bell correlations](CliffordMachine/docs/rotors-and-bell.md). The experiment
[`FlatGravity`](FlatGravity/README.md) has a [working note](FlatGravity/docs/flat-gravity.md) for its interpretation. The experiment
[`Distinctions`](Distinctions/README.md) has a short, readable account of its main results,
[Arithmetic from one pair](Distinctions/docs/arithmetic-from-one-pair.md), and a page of
[hypotheses](Distinctions/docs/hypotheses.md) still to be tested.

## Latest

**Bell correlations as one rotor** (`CliffordMachine/Rotors.lean`, `CliffordMachine/AharonovBohm.lean`, 2026-12-20). A
new direction, which replaces `BellCorrelations` as the working theory and takes none of its assumptions: an entangled
pair is one rotor, a relation, and the correlation is that rotor's scalar part squared.

- In any Clifford algebra the photon drops out of the comparison, `(ap)(pb) = ab` (`middle_drops`). Each record alone is
  random, the comparison depends on the settings alone, and one end's sign is a gauge (`gauge_compare`).
- That gives Malus's law and the correlation `cos 2(α − β)`, CHSH up to `2√2` and no more, against `2` for any local
  model (`chsh_le`, `local_chsh_le`). The rule is forced by consistency under mixing and by steering that cannot signal.
- GHZ on any number of records and W states come out with a deterministic meeting, some ends read locally and the rest
  set when the records are compared. With polarization and path together the same meeting gives Hong–Ou–Mandel, the
  delayed-choice eraser and the complex rule `|z|²` from the real one.
- Aharonov–Bohm is the same kind of fact: each arm alone is pure gauge, and the detector reads the rotor rule of the
  loop between them (`ab_fringe`).

The note, [Clifford machines: distinction, rotors and Bell correlations](CliffordMachine/docs/rotors-and-bell.md), has
the interpretation, the runs in `tools/` and the list of what is proved.

**Walks with their sites in ℤ[ζ₁₂]** (`AlgebraicPhysics/Z12Walk.lean`, `AlgebraicPhysics/TwistWalk.lean`,
2026-12-19 to 2026-12-20). A hop along a unit `d` projects the spin with `[1, d̄; d, 1]`, so sites and amplitudes share
one ring. The walk is a correct, isotropic 2 + 1D Weyl particle in the view its amplitudes are read in, and inert in
the perpendicular view at long wavelengths. Twisting the hop by the Galois map `ζ ↦ ζ⁵` gives three anticommuting
reflections and a velocity of rank 3, but every isotropic choice leaves an exactly flat line of zeros along the fourth
direction: a third axis, not yet a 3 + 1D Weyl particle. [The step is units; particles are
readings](AlgebraicPhysics/docs/units-and-readings.md) has the runs and the verdicts.

**Known physics on qubits, as a ladder** (`AlgebraicPhysics`, 2026-12-18 to 2026-12-19). Before asking the project's
own algebra to account for anything, [the baseline](AlgebraicPhysics/docs/baseline.md) runs known physics exactly:
the free Dirac walk (`DiracWalk.lean`), many fermions as matchgate circuits in 1 + 1D and 3 + 1D (`FermionWalk.lean`,
`WeylWalk.lean`, `FermionWeyl.lean`) and the Thirring interaction (`ThirringWalk.lean`). With the lower band filled,
the walk is Aleiner's Bethe-solvable fSim circuit, and on rings up to 2146 qubits its breathers come out at
sine-Gordon's masses with no fitted constant. The ladder is paused at rung 1, and its step is tested against the
tessarines (`TessWalk.lean`): motion is translation by the halves, the mass is the flip `j ↦ −j`, forced, and the
coin is forced up to the mass angle.

**Orientation algebras** (`OrientationAlgebras`, 2026-12-18). The four-integer algebras that reach every orientation
of 3D space without a singularity: the twisted pairs `i² = a`, `j² = b`, `ij = −ji`, which turns each makes exact,
and the icosians over `ℤ[φ]`, whose 120 units are all of them and turn space as the icosahedron, making the fifth
turns exact where no rational algebra can. The classical charts, Rodrigues and Euler, are quotients that add the
singularities. The [OrientationAlgebras README](OrientationAlgebras/README.md) has every result.

**Where the second half of light bending comes from** (`FlatGravity/Bending.lean`, 2026-12-17). Around a mass that does not
spin, general relativity can be written with space exactly flat: free fall has a velocity `w` with `w² = 2M/r`, and
neighbouring free-fall frames differ by a boost alone.

- Slow clocks give a pull that bends light by `2M/b`, half of what is seen (`pull_grad`, `pull_total`).
- The boosts along the ray add up to zero but do not commute, and a turn by the area `w` sweeps is left (`boost_comm`,
  `boost_split`). It equals the pull at every point of the path (`swept_eq_pull`), so light bends by `4M/b`
  (`bend_light`).
- The two are equal only when `w² ∝ 1/r`, which is inverse-square gravity (`double_iff`).
- At speed `v` the bending is `2M/b · (1 + 1/v²)`: everything gets the same turn, and only the pull depends on speed
  (`bend_eq`).

This is general relativity to leading order in `M`, in other coordinates, and predicts nothing new. The
[FlatGravity README](FlatGravity/README.md) lists what is proved and what is assumed.

**Bell correlations as a map carried along a path** (`BellCorrelations/Bell.lean`, 2026-12-17). The correlation of an
entangled pair of spins is `−cos(a − b)`, which no local model gives (`no_local_cosine` in
`CliffordMachine/Kuramoto.lean`). Its interpretation has since been replaced by the rotor direction above; the
results stay proved.

- A correlation that is linear in each setting direction, `−1` at equal settings and at most `1` in size has to be that
  cosine (`cosine_of_linear`).
- The singlet is a map from one side, through the source, to the other: a spin comes out flipped, and the correlation is
  half the trace of the closed path (`bond_flip`, `mean_path`). Each half alone is completely random.
- Two settings multiply to a scalar `cos(a − b)`, which the trace keeps, and a bivector of size `sin(a − b)`, which it
  drops. The dropped part is the part that does not commute, and it sets the size of the Bell violation (`spin_mul`,
  `spin_comm`, `singlet_chsh_sq`).
- If the paths turn the two halves, as gravity can, the correlation shifts by the difference of the turns and turning
  one setting gives it back (`carried_corr`, `carried_realign`). The turns are given, not computed from a metric.
- A record of one half, left in its surroundings, weakens the violation with no threshold. With `sin² t` measuring how
  full the record is, the largest `S²` left is `8 − 4 sin² t`, so the local bound `4` can still be broken until the
  record is complete (`recorded_chsh_le`, `recorded_chsh_reach`, `recorded_no_threshold`). This covers settings in a
  plane through the recorded direction. Noise in every direction at once does have a threshold (`noise_threshold`).
- What the bond loses, the record gains: the largest `S²` between one half and the record is `4 sin² t`, so the two
  shares never pass `8` together and can always reach it (`budget_split`, `budget_le`, `budget_reach`).
- Two bonds joined at a junction make one: measure one half of each of two singlets together, and every outcome leaves the
  outer halves, which never met, with a full-strength bond. Without the outcome they show nothing (`swapped_path`,
  `swapped_corr`, `swapped_chsh`, `swapped_unknown`).

This is standard quantum mechanics, proved; the [BellCorrelations README](BellCorrelations/README.md) has every result,
and the [working note](BellCorrelations/docs/bell-correlations.md) holds the interpretation, and marks it as such.

**Which pairs are Clifford algebras** (`CottLean/T/CliffordPairs.lean`, `CottLean/Nested/CliffordPairs.lean`,
2026-12-16). Over ℤ, with `⊕` as addition and nothing quotiented, `⊗` is Cl(0,1), `⊚` is Cl(1,0) and fraction `+` is
Cl(0,0,1). The generator is `ω`, and the residue that `x · (-x)` leaves is the Clifford norm. `*` is a Clifford algebra
for no form until 2 is invertible, yet every quadratic ring, `*` included, is the even part of one on two generators.
One level up, `C(C, C)` is a Clifford algebra over ℤ[i] and none over ℤ. [The rings on one carrier](docs/rings.md) has
the details.

**A Clifford simulator proved against the full state vector** (`CliffordMachine`, 2026-12-15). Every list of measurement
outcomes has the same probability from the stabilizer tableau as from all `2^n` amplitudes, for every circuit on every
number of qubits, adaptive ones included (`born_eq_machine`). The state vector itself runs on Gaussian integers, with
the square root and the probability's quotient deferred to the end (`Integral.lean`). The Walsh–Hadamard transform is
read off the tableau (`Fourier.lean`), H₂ is solved in a minimal basis, and H₄ is certified at two geometries.

## Where 3(B − L) comes from

The Standard Model's gauge group is `(SU(3) × SU(2) × U(1)) / Z6`, and that `Z6` is why quark charges come in
thirds. The [`AlgebraicPhysics`](AlgebraicPhysics/README.md) hypothesis reads it as the units of the Eisenstein
integers, acting on each field through the integer label `3(B − L)`: mod 3 it is color triality, mod 2 fermion
parity. That label is now derived in Lean rather than taken from a table. No charge value is input; the inputs
are physics:

1. **Anomaly cancellation** on one generation with a right-handed neutrino leaves exactly the integer lattice
   spanned by `6Y` and `(3(B − L) − 6Y)/3` (`Anomaly.lean`).
2. **Mass.** A tessarine phase is a symmetry of massive fermions exactly when it is Gaussian, acting the same on
   both halves of a Dirac spinor; without mass the axial phase `k` would do too (`VectorLike.lean`).
3. On the lattice, the charges that act the same on both halves are exactly the multiples of `3(B − L)`: the
   lepton's charge is `−3` times the quark's, and the `3` is the number of colors.
4. With `N` colors the label's sign is fermion parity exactly when `N` is odd, and `Z_{2N}` splits as parity
   × `N`-ality exactly then. `N = 3` gives `Z6`, the Eisenstein units.
5. In `ℤ[ζ₁₂]`, which holds the Gaussian and Eisenstein units together, the label acts as `ζ^(3(B − L))`. Its
   square is the Eisenstein unit, its cube the vector phase `i`, and it couples to an exactly gauge-invariant
   lattice field (`Charge12.lean`, `Lattice12.lean`).

What remains input is the matter content, anomaly cancellation itself, and that the charge is conserved for
massive fermions. [Where 3(B − L) comes from](AlgebraicPhysics/docs/charges.md) walks through it.

The next step is to get anomaly cancellation itself from the lattice, through the index of the overlap operator in a
gauge field. In 2D this is now exact: on a torus with one flux quantum, a field of charge `q` has index `q`, read as
half the signature of `γ⁵D_W` from certificates checked in the kernel, with no square root (`Index2D.lean`). In 4D it is
exact too: on a `2 × 3 × 2 × 3` torus with one flux quantum in each of two planes, the index is `q²·Q₁₂Q₃₄` for
`q = ±1`, the shape of the 4D abelian anomaly, `−1` for opposite flux and `0` for flux in one plane, from
144-dimensional certificates checked in the kernel (`Index4D.lean`, `Index4DIndex.lean`). Each of those four
fields also has a proved spectral gap, so its index holds for every Hermitian form near enough (`Gap4DIndex.lean`). That
reaches a non-abelian SU(2) field, whose index is exactly 2 (`NonAbelian4D.lean`).

## Tessarines, spinors and spacetime

This part of the [`AlgebraicPhysics`](AlgebraicPhysics/README.md) experiment asks how far one small commutative algebra, the **tessarines**, goes toward 3+1-dimensional physics. A tessarine is
`a + b·i + c·j + d·k`, with integer coefficients, `i² = −1`, `j² = +1`, `k = i·j`, and every unit
commuting with every other. It is the algebra of `CottLean`'s bicomplex integers
([The tower](docs/tower.md)), where `i·j` squares to `1` and plays the part of the tessarine `j`. The two
are not yet linked by a theorem.

The key step is a change of coordinates. With `e₊ = (1 + j)/2` and `e₋ = (1 − j)/2`, a tessarine splits
into two complex numbers `(z₊, z₋)`, and that pair is a **2-spinor**. Its ratio `z₊ : z₋` is a direction in
space. Each stage below is proved in Lean over the integers, with nothing quotiented:

| stage | file | what it shows |
|---|---|---|
| 1 | `Spinor.lean` | one tessarine is a spinor; multiplying by `k` rotates its direction, by `j` boosts it, and by `i` changes only a hidden phase |
| 2 | `TwoAxes.lean` | all tessarines act about one axis, so a round trip among them leaves nothing; across a second axis a round trip leaves a residual, and a loop of boosts leaves the Thomas–Wigner rotation |
| 3 | `Spacetime.lean` | spinors square to light rays; events are Hermitian matrices whose determinant is the Minkowski form, kept up to the unquotiented scale `\|det A\|²` |
| 4 | `Orders.lean` | over the infinitesimal `ε`, a shared order is the spinor's scale and a difference of orders puts its direction near a pole; a boost by `ω = 1/ε` is the headlight effect |
| 5 | `Dirac.lean` | with tessarine components, one matrix gives a left-handed and a right-handed Weyl spinor; `j` is `γ⁵`, flipping `j` is parity, and the mass pairing scales by `det A` |
| 6 | `Clifford.lean` | four gammas built only from tessarine operations satisfy the Clifford relation `γ^μγ^ν + γ^νγ^μ = 2η^{μν}`, and the Dirac operator squares to the Minkowski form |
| 7 | `Covariance.lean` | the gammas are Lorentz covariant: a spinor map carries the Dirac operator of one momentum to that of the transformed momentum, up to the unquotiented scale `\|det A\|²`, so the Dirac equation holds in every frame; boosting a particle at rest gives an integer solution with energy 5, momentum 4 and mass 3 |
| 8 | `Current.lean` | the Dirac current built from the gammas is a 4-vector that is never spacelike; for the moving particle it flows along with it at `4/5` |
| 9 | `Gauge.lean` | the Dirac equation on a lattice, coupled to a gauge field with `Z4` link phases, is exactly gauge invariant; plaquettes measure the field, and a uniform magnetic field is not pure gauge |
| 10 | `Lattice12.lean` | with `Z12` link phases the coupling stays exact, every charge couples through its power of one link field, and a flux of 30° a square exists that no `Z4` field reaches |
| 11 | `Axial12.lean` | the axial charge gauges too, covariant up to a conjugation; a bare mass breaks it and a Higgs restores it |
| 12 | `Doublers.lean` | the lattice operator has 16 species, half with each axial charge; the Wilson term lifts them and breaks the axial charge |
| 13 | `GinspargWilson.lean` | the Ginsparg–Wilson relation is a ring identity, and the overlap operator is exact in integers wherever its square root is, removing the doublers and keeping chirality |
| 14 | `Index2D.lean` | the overlap index in a 2D gauge field, computed exactly without a square root: in one flux quantum a field of charge `q` has index `q`, so the lattice zero modes give the 2D gauge anomaly |
| 15 | `Index4D.lean`, `Index4DIndex.lean` | the overlap index in a 4D gauge field, exactly: index `q²·Q₁₂Q₃₄` for `q = ±1`, `−1` for opposite flux and `0` for flux in one plane, from certificates checked in the kernel |

Beside the stages, `Conservation.lean` proves that a balance of energy and momentum in one frame is a balance in every
frame, and that on the 4D lattice the operator keeps lattice momentum along any direction its links do not vary in.

[Tessarines, spinors and spacetime](AlgebraicPhysics/docs/tessarines.md) explains each stage in plain
terms, with its theorems and what is still open.

## What it shows

**A number is a pair, and every value of it is a reading.** The same unreduced pair is read as a complex
number, a difference, a sum, a ratio, a product and a logarithm, and every relation between those readings
follows from one fact: `(S, D)` is the pair turned an eighth of a turn, `x ⊗ T(1,1)`. Each reading is the
homomorphism of its own algebra on the pairs: `⊕` and `⊗` are ℂ under `C`, `⊕` and `⊚` are ℝ × ℝ under
`(S, D)`, and `+` and `*` are a wheel under `Q`. Where a reading has no flat operation, as `P` has no
addition and `L` no product, the operation needs a nested pair. No reading needs π: the logarithm is a pair
of a scale in any base and a turn, `⊗` adds both, and the base is chosen only when converting. A base is
held by its own units, so `log_b` is defined for every base, `1`, `−1`, `i`, `0` and `ω` included, and a full
turn of `1` is kept apart from the identity `1`.

**Every inverse returns to 1 up to its own norm.** Multiplying by a fixed pair is a linear map of the
other pair, and its determinant is the product's norm. Since traction never reduces, where classical
arithmetic divides by the determinant, traction keeps the adjugate, and the determinant stays in the
coordinates as a residue: `x · (1/x)` is `1` with both coordinates scaled by the norm. The inverse fails
exactly where the norm is zero, and that is exactly where multiplying by the pair loses information. One
level up, where the coordinates are themselves ratios, every quadratic ring gets an exact inverse this
way, and the same rule holds: `z · (1/z)` is `1` scaled by one integer, which is zero exactly at a zero
denominator or a zero norm. On the integer points that is the flat product's own loss.

**One carrier holds every quadratic ring, exactly.** Traction's mediant `⊕` adds pairs coordinatewise.
With it, a single parametric product makes the pairs into the Gaussian integers, the dual numbers, the
split-complex integers, ℤ × ℤ, the Eisenstein integers and every other ring of rank two over ℤ. It uses
the same reading of the pair each time and needs no quotient. The model's own operations are members of
this family: angle addition `⊗` is the Gaussian product, and ordinary fraction addition `+` is the
dual-number product.

**Each product is a family of Möbius transformations.** Multiplying by a fixed pair is a 2×2 integer
matrix acting on the ratio. Its classical type, elliptic, parabolic or hyperbolic, is the ring's
discriminant. Its determinant is the norm, the quantity that decides whether the product can be undone.
Its fixed points are exactly the directions in which the product loses information. So each product is
fixed by a pair of points on the line of ratios. Carrying a product through another Möbius transformation
keeps all its laws and moves those points.

**The pair operations keep what classical formulas lose.** Written with ordinary fraction arithmetic,
tangent addition, relativistic velocity addition and the parallel sum all break down to `0/0` at an
infinite argument. The corresponding pair operations, `⊗`, the split-complex `⊚` and the parallel `∥`, lose
nothing there. The classical formula turns out to be the pair operation with both coordinates multiplied by
a factor that happens to be zero.

**Information loss is exact and bounded.** Given a result and one operand, the other operand comes back
exactly when the known one has non-zero norm. When it doesn't come back, the product has forgotten
exactly one integer of it, and keeping that one integer alongside the result is enough to recover it.

**Zero has two faces, and absence is never reached.** The `0` with an inverse, `Z(1, 1)`, keeps whatever it
multiplies; the absorbing `0·b = 0` is the zero-side mirror of `0ω`. `Q(0, 0)` and `Z(0, 0)` are the absence
of a value, and with an unreduced ratio as `Z`'s coefficient nothing reaches them: products never make a
coefficient `0`, and an exact cancellation leaves a residual, `x − x = 0·x`, keeping what cancelled. Its value
does not depend on how `x` is written, and `0/0` is the ratio of what cancelled, `(x − x)/(y − y) = x/y`. The
price is associativity: `+` counts exact cancellations, and grouping changes how many happen.

**The tower is forced, not chosen.** The mediant survives no quotient: no invariant coarser than the pair
itself, such as the ray or the ratio, is respected by it. No equality at all lets it stand beside
division. So each ring keeps its laws on the bare pairs, and division has to come from a second level,
pairs of pairs. That level gives each ring its exact inverse. It also builds ℚ(i) in two ways, as a
complex number with ratio coordinates and as a ratio of two Gaussian integers. The two hold the same
values, pay for division in opposite places, and each loses something the other keeps. Among the named
invariants, the angle and the ray turn out to be the same one, and the mediant always lies strictly
between its two parents.

## What is classical and what is new

Most of the individual facts are classical. ℤ[i] is ℤ[i] and a quadratic ring is a quadratic ring; the
wheel result is a case of Carlström's theorem; the mediant tree is the Stern–Brocot tree, extended to the
four signed quadrants; and the elliptic, parabolic and hyperbolic types are the classical classification
of Möbius transformations.

What belongs to traction is all of them sharing one set of unreduced pairs, and the exactness that sharing
forces:

- which of the model's lines hold at coordinate equality, which hold only under a named invariant, and
  what the exact coordinate result is otherwise;
- `0ω = 0/0` as the zero of every one of the rings and the bottom element of the wheel, at once;
- each product completing a classical formula at exactly the inputs where that formula collapses;
- the mediant as the one operation every ring shares and no quotient keeps;
- each inverse leaving its own norm behind as a residue, failing exactly where that product loses
  information, at both levels;
- each reading kept as a reading of the same pair, with every conversion between them explicit, including
  the ones that are not homomorphisms of the readings' algebras;
- `log_b` defined for every base, because a base is held by its units and a ratio over zero is a value, and
  the full-turn `1` held apart from the identity `1`, which no value can do;
- the residual of an exact cancellation, `x − x = 0·x`, which keeps absence unreachable and gives `0/0` the
  value of what cancelled, at the cost of an associative `+`.

The readings' algebras are classical: ℂ, the split-complex numbers as ℝ × ℝ in light-cone coordinates, and
the wheel of fractions. So are change of base, the polar form `C = |C|·e^(iA)`, and measuring angles in
turns. The second level's values are classical too: the Gaussian rationals, the inverse `z̄/|z|²`, the
adjugate identity behind Cramer's rule, and the bicomplex numbers. What is new is the unreduced
bookkeeping, which keeps the determinant where classical arithmetic divides it away.

## Reading the notation

- **No invariant is specified by default.** Two pairs are equal exactly when their coordinates are, so
  `T(1,2) ≠ T(2,4)`. The ratio, the ray (a positive multiple of both coordinates), the angle and the norm
  are invariants a use may specify, and a result that holds only under one of them says which. Each is
  read from the pair, never stored in place of it: the ratio is `Q`, the angle is the turn of `L`, and the
  norm is `N = p² + q²`. In radians the angle is `A = 2π·turn`, kept to the bridge (`A_eq_turn`). Away from
  `0ω`, the angle and the ray are the same invariant (`theta_eq_theta_iff_sameRay`, `turn_eq_turn_iff`).
- **The nine named values** are spelled the model's way. The four seeds are `0 = T(0,1)`, `ω = T(1,0)`,
  `_0 = T(0,-1)` and `-ω = T(-1,0)`. Between them are `1 = T(1,1)`, `_1 = T(1,-1)`, `-_1 = T(-1,-1)` and
  `-1 = T(-1,1)`, and `0ω = T(0,0)` is the ninth. In Lean they are `T.«0»`, `T.«ω»`, `T.«_0»`, and so on.
- **`-x` is `T(-p, q)`**, the numerator turned. So `-0 = 0`, and `T(0,-1)` is `_0`. The mediant's
  inverse `T(-p,-q)` is `-_x`.
- **The operations.**

  | | formula | reading |
  |---|---|---|
  | `x + y` | `T(ps + rq, qs)` | fraction addition |
  | `x * y` | `T(pr, qs)` | fraction multiplication |
  | `x ⊕ y` | `T(p + r, q + s)` | the mediant; the sum of the points |
  | `x ⊗ y` | `T(ps + rq, qs − pr)` | angle addition; the product of the points |
  | `x ⊚ y` | `T(ps + rq, qs + pr)` | the split-complex product; velocity addition |
  | `x ∥ y` | `T(pr, ps + rq)` | the parallel sum, `1/(1/x + 1/y)` |

  In each row `x = T(p,q)` and `y = T(r,s)`.


## Experiments

The repository holds more than one Lean library. `CottLean` is the specification that cott-engine cites.
Beside it, each **experiment** is a library of its own: a place to try a direction without being bound by
the specification's settled choices, and without changing what the engine cites.
[Experiments](docs/experiments.md) sets out how one is laid out.

| experiment | what it explores | README |
|---|---|---|
| `AlgebraicPhysics` | one algebra of unquotiented pairs for every kind of 2D motion, with a derivative layer; the electromagnetic charge side through the Eisenstein ℤ₆, with `3(B − L)` derived from anomaly cancellation and mass; the tessarine as a spinor, up to Weyl spinors, the Clifford relation and lattice gauge fields with doublers, Ginsparg–Wilson and the overlap index in a gauge field (exact in 2D and 4D); a baseline of known physics on qubits, quantum walks from the free Dirac walk to many fermions in 3 + 1D and the Thirring interaction, whose breathers match sine-Gordon's by Bethe ansatz; rung 1's step tested against the tessarines; walks with their sites in ℤ[ζ₁₂], planar and Galois-twisted; and the tessarines with a null pair as the conformal algebra Cl(4,1) | [`AlgebraicPhysics/README.md`](AlgebraicPhysics/README.md); [the baseline](AlgebraicPhysics/docs/baseline.md); [units and readings](AlgebraicPhysics/docs/units-and-readings.md) |
| `CliffordMachine` | a stabilizer tableau for Clifford gates and measurement, proved as the specification for GPU kernels, with the kernels beside it: the row rules against their matrices, the invariants, measurement and its outcomes, `CZ` as an Ising coupling, the cost and depth bounds that make it Gottesman–Knill, its equality with the full state vector, the Walsh–Hadamard transform read off the tableau, the spectra of Hamiltonians with H₂ solved and H₄ certified, and the Kuramoto dynamics with its Ising energy; and a new direction, an entangled pair as one rotor, with the middle dropping out of the comparison and Bell, GHZ, W states, Hong–Ou–Mandel, the delayed-choice eraser and Aharonov–Bohm read as comparisons of records | [`CliffordMachine/README.md`](CliffordMachine/README.md); [Memory: tableau vs. state vector](CliffordMachine/docs/representation.md); [rotors and Bell correlations](CliffordMachine/docs/rotors-and-bell.md) |
| `BellCorrelations` | no longer the working theory, which is now the rotor direction in `CliffordMachine`; the correlation of two entangled spins: what forces the cosine, what allows the violation, the singlet as a map carried along a path, paths that turn the halves, and how a record of one half weakens the violation with no threshold and gains exactly what the bond loses, and two bonds joined at a junction into one | [`BellCorrelations/README.md`](BellCorrelations/README.md); [working note](BellCorrelations/docs/bell-correlations.md) (history) |
| `FlatGravity` | gravity with space exactly flat, carried by slow clocks and boosts: where the second half of light bending comes from, why the two halves are equal, and the same turn round an orbit | [`FlatGravity/README.md`](FlatGravity/README.md); [working note](FlatGravity/docs/flat-gravity.md) |
| `OrientationAlgebras` | four-integer algebras that chart every orientation of 3D space without singularities, as alternatives to the quaternions: the twisted pairs `i² = a`, `j² = b`, `ij = −ji`, their turns `q·v·q̄` with the scale kept, why the definite members have no singular element and the split one does, and which turns each makes exact; the icosians over `ℤ[φ]`, whose 120 units of norm 1 are all of them and turn space as the icosahedron; and the classical charts, Rodrigues and Euler, as quotients that add the singularities (half turns, gimbal lock) the pairs do not have | [`OrientationAlgebras/README.md`](OrientationAlgebras/README.md) |
| `Distinctions` | a graph of binary partitions with no values, where values and the names of the two operations belong to a perspective; the foundation, two sides that cancel under both operations with labels that depend on the reading, modelled by a currency trade; what it forces (the opening rules, numbers as rounds of `split`) and what it does not (`a * a = -1`, which needs the same values in both readings); and the natural numbers, integers and rationals built from graphs, with distributivity as the one thing added; and the smallest recipes that open pairs, listed in full, with what swapping `+` and `*` does to them; one relation, a pair and its two closings, whose uses reach exactly the naturals, integers, rationals and square roots; and graphs with a branch node, where distributivity is the rule linking `*` to `+`, and where one graph run with each operation gives the logarithm at every fraction | [`Distinctions/README.md`](Distinctions/README.md) |
| `Ticks` | a distinction graph that settles instead of being solved: coordinates belong to a character and change only by its own ticks, with five constraints on order and alignment; planes and directions that are not given but emerge, a second plane where three places must be half a turn apart; lattices built as graphs, cubic, face-centred cubic and others, that fill with valid coordinates from one, on every walk tried, and true distance in the face-centred one, proved from its steps being equally long; order proved to settle from any values, and a loop that never rests; and how angles settle, measured | [`Ticks/README.md`](Ticks/README.md) |

## Building

Lean `v4.33.0` and Mathlib `v4.33.0`, pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get
lake build
```

`lake exe cache get` downloads Mathlib's prebuilt files. Without it, the first build compiles Mathlib
from source.

## Checking the axioms

```
lake env lean AxiomCheck.lean
```

After a build, this walks every declaration in every module of `CottLean` and of each experiment, not a
chosen list. It fails if any
of them depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` is the
axiom `sorryAx` and a `native_decide` adds one of its own, so either would fail it. On success it prints
how many declarations and modules it checked.

CI runs the build and this check on every push (`.github/workflows/build.yml`). It also regenerates
`declarations.txt` and fails if the committed copy differs.
