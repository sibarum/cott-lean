# The step is units; particles are readings

Part of the [`AlgebraicPhysics`](../README.md) experiment. A working note, 2026-12-18. It reframes the
[particle sketch](particles.md) on the pattern that worked in the [Clifford machine](../../CliffordMachine/docs/machine.md),
and sorts what the sketch has into what that pattern keeps and what it sets aside. Claims are marked **established**
(known physics), **proved** (Lean, file named), or **hypothesis**.

## Why

The Clifford machine was never asked to invent its dynamics. A gate is a unit of the algebra acting on the state. The
work was only to find a quotient of the state that those units carry along, and to prove where they stop carrying it:

| Clifford machine | what it is |
|---|---|
| amplitudes in ℤ[i], the scale `√2` deferred to the last step | the unquotiented state (`Integral.lean`) |
| the gates, scaled unitaries over ℤ[i] | the dynamics: units of the algebra, nothing else |
| the tableau, the state up to phase | a quotient the gates descend to, as row rules |
| the tableau agrees with the full state for every adaptive circuit | the quotient is faithful (`machine_eq_iborn`) |
| `T`: a sum of two Pauli strings, so no row rule | the boundary, a question of rank, not scale (`t_not_pauli`, `qft4_not_clifford`) |
| Born's rule as an unreduced pair of naturals | a reading, taken last (`iborn`) |

The qubit was found there as a reading of the algebra, not placed in it.

The particle sketch went the other way. Single particles kept the pattern (§§2, 3c, 3d below), but once particles had
to move and meet, nothing supplied the motion, so rules were written for it: Newtonian matter, mirrors at meetings, a
source law, an emission amplitude, a site-occupancy rule. Each was checked against known physics, and each check
opened the next gap. That is the case-by-case engineering rule 5 of the sketch counts as unforced bits.

## The reframe

Ask the Clifford machine's question of the large algebra.

1. **The state** is unquotiented: values over ℤ[ζ₁₂] (spinor pairs, as in `Lattice12.lean`) on a lattice, every scale
   kept as a pair.
2. **The step** is one tick, assembled only from
   - translations of the site lattice,
   - multiplication by units of the ring,
   - scaled unitaries over the ring acting on values (`W·W† = s`, the sort of §3d),
   - and, if the gauge field is state, the same acting on links.

   Any other component is unforced bits, entered in the ledger at the end of this note.
3. **Particles, labels and charges are readings**: quotients of the state. For each, prove which steps descend to it
   (its "row rules") and which do not (its `T`).
4. **A meeting is not a rule.** It is whatever the step does to two readings at once. Reflection, annihilation,
   exclusion and emission are to be found in it, or their absence proved.

What used to be the sketch's rules become tests the step must pass: light at c, matter moving by its label, never
passing through.

## What already has this shape

These results are readings and what descends to them. They stay, and they are the vocabulary for the step.

| reading | what it forgets | what descends to it | Lean |
|---|---|---|---|
| the label `P = H·H†` of halves `H = [ψ χ]` | exactly U(2) on the halves, kept as pairs | every `A` with `det A = 1`; mass `det H` kept | `momentum_eq`, `label_fixes_halves`, `momentum_transform`, `mass_eq_coupling` |
| the label of a ℤ[ζ₁₂] spinor | all twelve phases | as above, over any ring with a conjugation | `phase_invisibleR` |
| one half of a tessarine | the other half (the multiples of `1 − j`) | every ring operation; no commutator survives | `readPlus`, `reading_kills_commutators` |
| plaquettes (the gauge quotient) | local unit gauge changes | the gauge-covariant Dirac operator, every charge `ζ^q` | `plaquette_gauge12`, `dirac_gauge12`, `charge_covariant` |
| lattice momentum (the Fourier reading) | position | every translation-invariant hop | `momentum_kept` |
| scale-1 turns | nothing: they are the lattice's own symmetries | Paulis, phases, swaps; Hadamard at scale 2 | `unit_scale_entries`, `hadamard_clifford` |

Two of these are already the Clifford story in small.

- **§3c's clock is in the kernel of the label.** The label forgets exactly the U(2) mixing of the halves, and one tick
  of self-interaction is such a mixing, `W = n + G`, a scaled unitary (proved, `tick_unitary`). In a walk this is
  where the coin acts. In the Dirac quantum walks the coin's mixing of left and right is the mass (established:
  Bialynicki-Birula 1994; Meyer 1996; D'Ariano and Perinotti 2014). Whether the Dirac walk's mass coin is one of the
  sketch's mixings is not yet checked. It may not be, since the second half is the right half *conjugated*.
- **§3d is the `T` boundary already found.** Scale 1 is the lattice's symmetries, powers of 2 stay Clifford, an odd
  prime in the scale is magic. That sorts the coins before any is chosen.

Kinematic identities of the label also stay proved, but they are facts about the reading, not evidence for any
dynamics: `lorentz_force`, `absorb_raises_mass`, `no_free_emission`, `kick_transverse`, `null_mink`, `one_ratio`,
`spin_transform`, the Fierz identities of §2. They hold for known physics in any formalism with spinors.

## What is set aside as rules

These stay in [particles.md](particles.md) as written, with a note. They are no longer rules of the model. Each becomes
a target: the step reproduces it, refutes it, or it is counted as unforced bits.

| sketch | rule | becomes |
|---|---|---|
| §0, rule 2 | light moves at c, always | a theorem to prove of the step: a massless reading moves one site a tick |
| §0, rule 3 | matter loosely Newtonian; the field turns the label | how the label reading moves under the step |
| §0, rule 4 | never pass through; reflect or combine | what the many-body step does to two readings (question 2) |
| §3a | the field acts each tick by the Cayley pair | the Cayley pair stays as a unit action that descends to the label (`cayley_pair`, `field_keeps_mass`); that it is the field's action is the target |
| §3a | a meeting is the mirror `Q·adj X·Q` | target: Compton backscatter, `mirror_rest` |
| §3b | the field of a source is the traceless part of `R · adj P` | target: Coulomb and Lorentz from the link field's own step |
| §3e, §3f | the optical mode, photon heights | consequences of the rules above, set aside with them |
| §3g | the emission amplitude `q·(P'/(P'·K) − P/(P·K))` | target: Low's soft amplitude (established), which was imported, not derived |
| §3h | `E = ħω` from labels kept in meetings | half stays: phase gradients kept is the Fourier reading; labels kept in meetings is a rule |
| `Occupancy.lean` | rules A, B and `meetOne` | target: one fermion per site and particle–antiparticle annihilation (`annihilate_iff_conj`) |

The known-physics numbers gathered along the way stay as targets with their sources: the Gerasimov–Drell–Hearn
integral for `g − 2`, Klein–Nishina, the gamma-ray-burst bound on dispersion.

## The questions, in order

**0. What indexes the sites.** `Gauge.lean` and `Lattice12.lean` put values over ℤ[ζ₁₂] on the hypercubic ℤ⁴. The
2026-12-17 picture runs the automaton on ℤ[ζ₁₂] itself, rank 4, physical space its projection (`Window12.lean`,
`Perp12.lean`). There, multiplication by a unit of the ring also moves sites: `ζ` turns by 30°, `2 + √3` trades
physical for perpendicular. Ring units would then act on both the sites and the values, which is the reframe's own
ask. The two disagree on dimension: the ℤ[ζ₁₂] projection is a plane, the label is 3+1. *Model.*

**1. The one-body step.** Shift by the spinor's components, then a coin that is a scaled unitary over the ring. Prove:
a massless reading moves exactly one site per tick (rule 2 as a theorem); the label reading descends under the coin;
the coin's mixing is the mass, the coupling `det H`. Compare with the Dirac walks (established), and check whether the
sketch's conjugated second half matches their mass coin. *Proof.*

**2. Many bodies.** A field over sites evolving by units is linear: two waves pass through each other. The Clifford
machine gets interaction from two-qubit gates on a tensor product, so the state here needs a many-body space. The
leading candidate (hypothesis) is the exterior algebra over sites, the fermions' own space. There `x ∧ x = 0`, so one
fermion per site is a property of the space, not a rule, and rule 4 and `meetOne` would be read off it. The gauge
links as state with their own step, from plaquettes, are how charges would see each other. *Model.*

**3. Each reading's row rules and its `T`.** For every reading in the table above: which steps descend, and the first
step that does not. The scale sort of §3d is the expected first boundary. *Proof.*

**4. Run it, and audit it.** An exact run (particle-probes.md 13) handed to the audit (14), compared at the same scale.
*Numeric.*

## Rung 1's step, entered (2026-12-19)

The [baseline](baseline.md) paused at rung 1 to put this note's questions to a step known to be right. That step is
the 1 + 1D Dirac walk with many fermions and the Thirring meeting. Its continuum is the massive Thirring model, whose
breather tower it reproduces. This section takes it apart into the components the reframe allows and the ones it
does not. [`TessWalk.lean`](../TessWalk.lean) proves the one-body part.

**A site is one tessarine.** In 1 + 1D a site holds a left-mover and a right-mover, two Gaussian integers: exactly a
tessarine's two halves `x₊`, `x₋`. In those terms the walk has three parts.

* **Motion is translation by the halves.** The tick is `(1 + j)·T⁻¹ + (1 − j)·T` after the coin. That is rung 0's
  walk at twice the scale (proved, `step_eq`; the 2 is a deferred scale). The zero divisors `1 ± j`, which
  [`Reading.lean`](../Reading.lean) justified as what makes a hidden quotient possible, are what send the halves apart.
* **No tessarine is the mass.** Multiplication acts on each half alone, so it never mixes the movers (proved,
  `no_mult_mass`).
* **The mass is the flip `j ↦ −j`.** The flip is a ring automorphism that swaps the halves, and the coin is
  `n + i·m·flip` (proved, `jflipHom`, `coinT_massCoin`). It commutes with the charge phase `i` (proved,
  `coinT_charge`).

Read the other way, as a tessarine acting on the pair of movers, the roles trade. The mass coin is the tessarine
`n + m·k`, and the shift, which treats the movers differently, is no tessarine (proved, `massCoin_mat`,
`mat_diagonal`). Either way the step needs exactly one thing beyond translations and multiplication: the flip.

**How much is forced.**

* **The flip is the only choice.** The ring automorphisms of the tessarines that fix the charge phase `i` are the
  identity and the flip (proved, `aut_fix_i`). A charge-keeping step that is not a plain multiplication has nothing
  else to use.
* **The coin is forced up to a phase and one ratio.** Every parity-symmetric coin `[p, q; q, p]` whose `C·C†` has no
  off-diagonal part becomes, times `p̄`, the mass coin of `|p|²` and an integer `r` (proved, `coin_forced`). What is
  left is an overall phase, a vector phase no label reads, and the mass angle `tan μ = r/|p|²`.
* **Many bodies: the exterior algebra (question 2) works.** The many-fermion walk is the exterior power of the
  one-body walk: its amplitudes are the minors (`FermionWalk.lean`). Exclusion is a property of the space, as the
  hypothesis said. The Jordan–Wigner qubits are an encoding of that space. They are local in 1 + 1D and not in 3 + 1D
  (`FermionWeyl.lean`).
* **The meeting is the general on-site interaction.** A number-conserving gate on a site's two modes is a phase on
  the empty site, a 2 × 2 block on the singly occupied ones and a phase on the full one. So it is `fock(C)` times
  `exp(iχ n₀n₁)`, up to an overall phase (established, elementary). The Thirring meeting adds nothing but the one
  angle `χ`.
* **The doubling is a consequence, not a bit.** The free walk splits into two sublattices that never touch (rung 1),
  as every local lattice fermion doubles (Nielsen–Ninomiya, established; `Doublers.lean`).

**Answer to question 1.** The sketch's chirality writes the second half as the right half conjugated, `χ = ψ̄_R`
(§3c). In those variables the Dirac mass is not linear over `ℤ[i]`, so it is not a mixing `[ψ χ]·W` (proved,
`sketch_not_linear`). It still keeps every charge `(u, ū)`: it is a Dirac mass, not a Majorana one (proved,
`sketch_charge`). On a particle at rest it is the vector phase `(u, ū)`, `u = n + i·m` (proved, `sketch_rest`), which
is §3c's clock.

So §3c's `charge_forbids_mixing` is right about linear mixings, and they are Majorana. But the Dirac mass is not
among them, and it does not forbid that mass. §3c's statement that a free charged particle's halves do not move holds
for a particle at rest. In motion, the mass mixes the halves through the conjugation.

**What the cost ledger changes in §3d.** §3d's hypothesis is that a turn is magic when its scale has an odd prime.
That is true of one particle read as a qubit (`DiracWalk.massCoin_clifford`). For many fermions the free step is a
matchgate circuit at every angle, which is classically cheap. So in the fermions' own reading the scale of the coin
does not decide the cost. The interaction does: the meeting leaves the matchgate class exactly when `χ ≠ 0`
(`ThirringWalk.thirring_matchgate_iff`).

**What stays open.**

* **Question 0, the sites.** Rung 1 runs on ℤ in 1 + 1D and on the body-centred cubic lattice in 3 + 1D, not on
  ℤ[ζ₁₂]. The next section runs a walk there: it works in 2 + 1D, and the dimension question stays.
* **The 3 + 1D walk.** It splits the spinor along `σ_x`, `σ_y`, `σ_z` in turn. Those are non-commuting maps on pairs,
  in line with "non-commutativity lives in the maps", but not derived from the tessarines here.
* **The two angles.** `μ` and `χ` are free. The ring reaches particular ones at small scale: `μ ∈ {π/6, π/4, π/3}` and
  `χ` a multiple of `π/6`. But the continuum needs `μ → 0`, which takes large scales. Nothing selects a value.

## The walk on ℤ[ζ₁₂] sites (2026-12-19)

Question 0, run: a Weyl walk on the rank-4 lattice ℤ[ζ₁₂] itself, with positions and amplitudes in the same ring
([`Z12Walk.lean`](../Z12Walk.lean), `tools/Z12WalkBench.java`).

* **The hop.** A hop along the unit `d` sends the two halves of the spin along `d` to `x + d` and `x − d`. At scale
  2 the projectors onto those halves are `[1, d̄; d, 1]` and its partner with `−d`. So **the spin axis of a hop is the
  hop's own direction, read as a phase**. The projectors are idempotent, orthogonal, Hermitian and sum to 2
  (proved, `proj_sq`, `proj_orth`, `proj_add`, `proj_herm`). The hop is local, and twice a unitary: the reverse hop
  undoes it at scale 4 (proved, `hop_inv`). A tick is the six hops along `1, ζ, …, ζ⁵`, then the same six reversed.
* **It moves in the view its amplitudes are read in.** The linear term of a tick pairs each hop's phase, read through
  a view `σₘ`, with its spin axis, read through `ζ`. Over the six hops that sum is `3k` in view 1, mirrored in view
  11, and zero in the perpendicular views 5 and 7 (proved, `firstOrder_views`). The long-wavelength reading is a
  2 + 1D Weyl particle, speed 6 per tick of twelve hops. Perpendicular momentum `k′` enters only as `ε ∝ k′³`
  (1.13 to 2.87 `k′³` by direction), and with a mass coin as `ε − μ ∝ k′⁶`. Read the amplitudes through `σ₅` and the
  same ring-level walk moves in the other view. The step does not choose which view is space; the reading does.
* **The order of the hops is a free choice, and it sets the isotropy.** In sequential order the speed varies with
  direction at relative order `k²` (a spread of `1.06 k²`), like the square-lattice walk (`1.55 k²` at the same
  quasi-energy). Pairing orthogonal axes, `(1, ζ³)(ζ⁴, ζ)(ζ², ζ⁵)`, makes three square-lattice steps turned by 0°, 120°
  and 60°. Their `cos 4φ` errors cancel, and the spread falls to relative order `k⁴`: `2.5·10⁻⁶` at `k = 0.1`, against
  `1.5·10⁻²` for the square lattice. What is left is an isotropic `−0.084 k²`.
* **Doubling is worse than on ℤ².** In a four-dimensional Brillouin zone the zeros of a two-band walk are generically
  lines: three conditions in four dimensions. The bench finds them, 1291 and 2271 zeros on a 48⁴ grid away from the
  quarter-period points, for the two orders. Of the zeros at the quarter-period points, 16 are clean copies of the
  origin, speed 6 in the physical view and none in the perpendicular. The other 159 (sequential) or 158 (paired)
  have cones that also move in the perpendicular view, at rms speeds up to 4 there. Excitations at those momenta
  travel through perpendicular space, out of any window. Rank 4 does not tame the doublers; it adds species that
  leave the view.
* **The window.** The walk runs on the whole lattice. On the quasicrystal alone, the window's points, a hop along
  `ζʲ` moves the perpendicular position by `ζ⁵ʲ`, so the step is not closed there and would need a rule at the
  window's edge. Not attempted.

**Verdict.** The ring carries a correct 2 + 1D Weyl/Dirac walk with sites and amplitudes in one ring, more
isotropic than the square lattice with the right order, and its perpendicular direction is inert at long
wavelengths. Against it: the view is a plane, so the dimension disagreement of question 0 stands, now with a working
walk on the plane side. And the lattice artifacts, the doublers, move through the perpendicular space.

## Ledger of unforced bits

Every component of the step that is not a translation, a ring unit, or a scaled unitary over the ring.

| component | why it is there | status |
|---|---|---|
| the flip `j ↦ −j` (rung 1: the mass in the chiral reading, the motion in the rest-frame one) | the only thing beyond translations and multiplication the walk needs | **forced**: the only automorphism fixing the charge phase (`aut_fix_i`); one addition to the allowed list |
| the zero divisors `1 ± j` in the shift | send the halves apart | ring elements, not units; the scale 2 is deferred |
| the mass angle `μ` | the mass | **unforced**: any rational angle (`coin_forced` leaves exactly this) |
| the exterior algebra over sites | many fermions, exclusion | question 2's hypothesis; works (`FermionWalk.lean`) |
| the meeting phase `χ` | the interaction | form forced (the general on-site gate); angle **unforced** |
| the meeting on the coin's own pair | one flavour, the massive Thirring model | **unforced**: Bisio et al.'s placement is as local and gives two flavours |
| the hop projector `[1, d̄; d, 1]` (sites in ℤ[ζ₁₂]) | the spin axis along the hop | allowed: a scaled unitary over the ring, scale 2 (`proj_sq`, `hop_inv`) |
| the order of the six hops | isotropy | **unforced**; pairing orthogonal axes cancels the cubic anisotropy |
| which embedding reads the amplitudes | picks the view the walk moves in | a reading, not a step component (`firstOrder_views`) |
