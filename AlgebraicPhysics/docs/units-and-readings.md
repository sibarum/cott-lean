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

## Ledger of unforced bits

Every component of the step that is not a translation, a ring unit, or a scaled unitary over the ring.

| component | why it is there | status |
|---|---|---|
| *(none yet; no step is written)* | | |
