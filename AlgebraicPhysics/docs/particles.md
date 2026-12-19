# Particles on the lattice: a formal sketch

Part of the [`AlgebraicPhysics`](../README.md) experiment. A back-of-the-envelope formal definition, not an
implementation guide. *Status: redrafted 2026-12-18 in 3+1. Claims are marked **established** (known physics),
**derived** (follows on paper), **proved** (in `Particles.lean` or the file named), or **hypothesis**.*

**Reframed 2026-12-18: [the step is units; particles are readings](units-and-readings.md).** The sketch is now read
on the Clifford machine's pattern: the dynamics is one step built only from translations, ring units and scaled
unitaries over the ring, and particles, labels and charges are quotients of its state. What here is a reading (§2,
§3c, §3d, §4, and the Cayley pair of §3a as a unit action) stays. The rules for motion and meetings (§0 rules 2–4, the
mirror of §3a, the source law of §3b, §3e–§3g, the meeting half of §3h, `Occupancy.lean`) are kept as written but are
no longer rules of the model: each is a target the step must reproduce, refute, or pay for as unforced bits.

"Rational" here means an unquotiented pair over the ring at hand, never an element of ℚ. A quotient is taken late, by
name, and lands in its own type.

## 0. The rules

These are the commitments. Everything after them is read off the algebra.

1. **Space is a lattice; time is ticks.** Positions are lattice points. Time is not a lattice coordinate: it is the
   count of ticks.
2. **Light moves at c, always.** A photon advances along its own null direction every tick, and never changes speed.
   When it meets matter it is reflected or absorbed. Photons meeting photons do neither: they interfere (§4).
3. **Matter is loosely Newtonian.** It has a position and an energy-momentum. The field it sits in changes the
   energy-momentum; the energy-momentum moves the position. Every tick, matter interacts with itself or with
   something adjacent.
4. **Particles never pass through each other.** On meeting they are reflected, or they combine, annihilation
   included.
5. **Nothing physical is imposed.** Relativity, mass and charge are not rules. They are read off the algebra, and a
   rule that has to be added by hand is counted as unforced bits.

## 1. The algebra

- **Ring: ℤ[ζ₁₂]**, one Gaussian and one Eisenstein integer together: the smallest ring holding both `i` and `ζ₃`
  (established; `Charge12.lean`). Its 12 roots of unity are the charge phases (§4). Quotients of it are kept as pairs.
- **Spinors: pairs `ψ = (a, b)`** over the ring. A tessarine's own spinor is one (`Spinor.lean`).
- **Events and labels: Hermitian 2×2 matrices**, `[T + Z, X − iY; X + iY, T − Z]`, with `det = T² − X² − Y² − Z²`,
  the Minkowski interval (proved, `Spacetime.lean`, `det_event`).
- **Lorentz transformations:** `H ↦ A·H·A†` with `det A = 1`; spinors go `ψ ↦ Aψ`. In general the determinant is
  multiplied by `|det A|²` (proved, `det_transform`), so `det A = 1` keeps every interval and every mass. Rotations and
  boosts are both such `A`, with entries in the ring or kept as pairs. Examples: `1 + k` is a quarter turn and `2 + j`
  the boost with `γ = 5/3` (proved, `rotZ_event`, `boostZ_event`).

### Why the tessarines: a reading is a quotient

If what limits physics is observability, the thing to look for is a hidden quotient: a reading that keeps part of a
state and hides the rest. The tessarines are chosen for that, with every basis unit justified. `i² = −1` is there for
totality. `j² = +1` was chosen for reversibility, and it also brings zero divisors, without which nothing can be
hidden. `ε` is a scalar, an order of magnitude, not a basis unit. Non-commutativity would be a tuning, and nothing is
tuned, so `ij = ji` and `k² = i²j² = −1`. That makes the tessarines the natural algebra for these principles.
`Reading.lean` proves the pieces:

- **The reading of one half is a ring map.** The tessarines are a commutative ring (`instCommRing`), and
  `x ↦ x₊` and `x ↦ x₋` are ring maps to the Gaussian integers (proved, `readPlus`, `readMinus`).
- **What it forgets is the other half.** `x₊ = 0` exactly when `x` is a multiple of `1 − j` (proved,
  `readPlus_eq_zero_iff`). A tessarine both readings miss is zero (proved, `hidden_half`), and the hidden part is
  not empty: `1 − j` reads `0` on one half and `2` on the other (proved, `one_sub_j_hidden`). The zero divisors
  `(1 + j)(1 − j) = 0` are what the quotient uses (proved, `zero_divisors`).
- **Why `j`: a field hides nothing.** Every reading of a field into a nonzero ring is injective (proved,
  `field_hides_nothing`). ℂ alone, the algebra of totality, has no hidden quotient. `j`'s zero divisors are what
  make one possible, so the hidden quotient justifies `j` as well as reversibility does.
- **Why commuting: readings can't see non-commutativity.** Every reading into a commutative ring kills every
  commutator `ab − ba` (proved, `reading_kills_commutators`), so non-commutativity in the numbers would be invisible:
  unforced bits. Anticommuting units are worse. If `ji = −ij` for two units, as in the quaternions and the
  split-quaternions, every commutative ring that reads them has `2 = 0` (proved, `anticommuting_unreadable`). Those
  algebras have no reading into ℂ or the Gaussian integers at all.
- **Non-commutativity lives in the maps.** The Lorentz matrices, the Paulis and the magic tick (§3d) act on pairs
  and do not commute. The values commute and the transformations don't, which is quantum mechanics' own split:
  commutative scalars, non-commutative operators.

This is §4's working rule made algebraic: a value read in quantum mechanics is the image of a state under a ring map
that keeps one half and quotients out the other.

## 2. The label is energy-momentum

A particle's label is its energy-momentum, a Hermitian matrix

  `P = [E + p_z, p_x − i·p_y; p_x + i·p_y, E − p_z]`, with `det P = E² − |p|²`.

- **A photon is one spinor.** A massless label has `det P = 0`, so it has rank one: `P = ψψ†` (proved, `null_det`).
  Its coordinates `(|a|² + |b|², 2·a·b̄, |a|² − |b|²)` are exactly null for every spinor (proved, `lightRay_null`).
  Over the Gaussian integers they form a Pythagorean quadruple.
- **Matter is two spinors, and mass is their coupling.** A massive label splits into two null halves,
  `P = ψψ† + χχ†`, and

    `det P = c · c̄`, where `c = det[ψ χ] = ψ₀χ₁ − ψ₁χ₀`

  (proved, `mass_eq_coupling`). Mass squared is how far apart the two halves point. Parallel halves, `c = 0`, give no
  mass: that is light again (proved, `massless_iff`). This is the Dirac mass term, which couples a left-handed and a
  right-handed Weyl spinor (established). The second half `χ` is the right-handed one, conjugated, and every label
  satisfies the Dirac equation with `c` as its mass (§3c, "Chirality").
- **Two photons make mass.** `(1, 0)` and `(0, 1)` are each massless, and together they have `det = 1` (proved,
  `two_photons_mass`). Mass is not additive: it is a coupling. In general the mass of two photons is the product of
  their light rays: in `lightRay`'s integer coordinates,

    `2 det (ψψ† + χχ†) = T₁T₂ − X₁X₂ − Y₁Y₂ − Z₁Z₂`

  (proved, `two_photon_mass`), which reads `E₁E₂(1 − cos θ)` with `θ` the angle between them (the invariant mass of a
  photon pair, established). It lies between `0` and `2T₁T₂` (proved, `two_photon_mass_range`, from the Lagrange
  identity `(T₁T₂)² − (v₁·v₂)² = |v₁ × v₂|²`): zero when the photons are parallel (`massless_iff`), largest back to
  back (`back_to_back`). The cosine is never taken: the pair `(v₁·v₂, T₁T₂)` is kept.
- **The label transforms as an event.** `(Aψ)(Aψ)† + (Aχ)(Aχ)† = A·P·A†` (proved, `momentum_transform`), so the mass is
  kept by every `A` with `det A = 1`.
- **Velocity comes from the label.** The velocity is the unquotiented pair `(p, E)`: `E` is half the trace of `P`, and
  `p` its other three components. It is never above c, because `E² ≥ |p|²` (derived).
- **Spin is the difference of the halves.** The sum of the halves' null matrices is the momentum; their difference,
  `S = ψψ† − χχ†`, is the spin. With the halves read as left and right (§3c), `P` is Dirac's vector current and `S`
  its axial current, which is the spin vector (established). Spin is orthogonal to momentum, `S·P = 0`, and as long
  as the mass, `det S = −det P` (proved, `spin_orthogonal`, `spin_length`; Fierz identities, established). So the
  two halves give all three: sum = momentum, difference = spin, coupling = mass.

## 3. What follows

- **Mass is emergent** (derived). No particle type carries a mass. It is the coupling `det[ψ χ]` of a particle's two
  halves, so anything that changes the halves changes it. A free charge has no field of its own, so this is
  its whole mass; a pattern adds the energy its charges share (§3e).
- **Combining adds labels** (derived). Adding conserves energy and momentum together. The new mass is the
  determinant of the sum, not the sum of the masses, so kinetic and binding energy become mass. The established case:
  about 99% of the proton's mass is binding, not its quarks' masses.
- **Annihilation splits a label into its null halves** (derived). Any massive label is two photon labels. At rest,
  the halves are back to back, as when an electron and a positron annihilate.
- **Absorbing a photon raises the mass** (proved, `absorb_raises_mass`). Adding `φφ†` to a massive label raises the
  determinant by `2(E·T − p·k) > 0`, so absorbed energy appears as mass: `E = mc²` without imposing it. That holds
  for a composite, whose mass includes its parts' energy. For an elementary fermion it would give electrons a spread
  of masses, and a free electron cannot absorb a photon (established), so an elementary fermion meeting a photon
  does not absorb it: it is mirrored (§3a).
- **Motion** (rule 3, a hypothesis to be made exact). Each tick, a particle's position moves by its velocity pair,
  and the part of a step not yet taken is carried exactly to the next tick, so position stays on the lattice and
  nothing is lost. The field turns `P`, and contact changes it (§3a).

## 3a. How the field acts

There are two channels, and they divide the work cleanly: the field turns a label, and contact changes it.

**The field turns the label, and keeps the mass.**

- At a particle, the field is a traceless 2×2 matrix `X`. In electromagnetism it is `(E + iB)·σ` (established: the
  Riemann–Silberstein form). Its Hermitian part, from `E`, is a boost; its anti-Hermitian part, from `B`, is a
  rotation. Its six real components are the generators of the Lorentz group.
- One tick acts on both halves by the Cayley transform `(1 + X)(1 − X)⁻¹`. For a traceless `X`,
  `(1 + X)(1 − X) = 1 + det X` (proved, `cayley_pair`, from `X² = −det X`, `traceless_sq`). So the inverse is never
  needed: the step is the pair `((1 + X)², 1 + det X)`, exact over the ring.
- `det (1 + X) = 1 + det X` (proved, `det_one_add`). So acting on a label by `(1 + X)²` multiplies its determinant by
  `|1 + det X|⁴` and by nothing else. Divided by the pair's denominator, the new label is
  `A·P·A† / |1 + det X|²`, and its determinant is exactly `det P`: the mass is kept (proved, `field_keeps_mass`).
- That is the Lorentz force (established: the electromagnetic force changes energy-momentum but never rest mass). It
  is read off the algebra here: a traceless field and its Cayley pair, nothing added. To first order the step is
  `1 + 2X`, so `X` is half the tick's generator, scaled by the particle's charge.
- **g = 2** (proved, in the form below). The field turns the spinors `ψ` and `χ` themselves, not just the label. So a
  particle's spin `S` (§2), built from the same spinors, turns by the same `A·S·A†` as its momentum (proved,
  `spin_transform`), and every product among turned events is multiplied by the one factor `|det A|²` (proved,
  `mink_transform`). Spin and momentum turned by one Lorentz transformation is the Bargmann–Michel–Telegdi equation
  at `g = 2` (established: at `g = 2`, `dS/dτ = (q/m)·F·S`, the same law as the momentum's; the spin's precession
  relative to the momentum goes as `g − 2`). In a magnetic step `n + G`, with `G` traceless and anti-Hermitian,
  the time axis is kept and every spatial dot product among turned events is multiplied by the same `s²`,
  `s = n² + det G` (proved, `mink_time`, `field_keeps_spin_angle`). So the angle between the spin and the momentum
  is kept exactly: helicity is constant, as at `g = 2`. It comes from the field acting on spinors, not from a
  magnetic moment put in. The anomaly `a = (g − 2)/2 ≈ α/2π` is zero here; where it can come from is below
  ("g − 2 needs meetings that see spin").

**Contact is a mirror, and keeps the mass** (particle-probes.md 21, 2026-12-18; this replaces "contact changes
the mass").

- **Absorption is out for an elementary fermion.** It always raises the mass (`absorb_raises_mass`, §3), and one
  fermion per site (§4) makes every meeting two-body. Fermions meeting antifermions annihilate (§4); every other
  meeting has to keep both masses.
- **The mirror.** With `Q = P + K` the total, each label goes to `Q·adj X·Q` over the scale `det Q` (`mirror`). The
  labels still sum to `Q` (proved, `mirror_sum`), each keeps its determinant, so masses are kept and a photon stays
  a photon (proved, `mirror_det`, `mirror_null`), and mirroring twice gives the labels back: the meeting is
  reversible (proved, `mirror_twice`). In the frame where `Q` is at rest it is the parity mirror `adj` of §3b, which
  reverses every momentum (proved, `mirror_rest`): backscatter in the centre-of-momentum frame. It is exact, with no
  root, and the same lemmas cover two fermions reflecting.
- **It is Compton scattering at 180°.** An electron of mass `m` at rest and a photon of energy `k` leave the photon
  with energy `k·m/(m + 2k)`, going back (proved, `compton_backscatter`): Compton's `k′ = k/(1 + (k/m)(1 − cos θ))`
  at `θ = 180°` (established).
- **It is forced, given one assumption.** If the outcome depends on the two labels alone, the outgoing labels lie in
  the span of `P` and `K` (a vector built covariantly from two vectors has nowhere else to point). Within it,
  conserving `Q`, keeping `det P` and keeping the photon null leave exactly two solutions: passing through, which
  rule 4 forbids, and the mirror (derived, not yet in Lean). So nothing is chosen. The assumption is that spin and
  phase play no part, and it is the one to watch: the spin `S` (§2) is a third vector, and with it other angles become
  possible.
- **A second quiet assumption: the mirror is blind to charge** (found 2026-12-18). As written it mirrors a photon
  off any fermion. Neutrinos do not scatter light (established), and Compton scattering's strength goes with the
  charge (the Thomson cross section, `∝ q⁴/m²`, established). So whether a photon and a fermion meet at all has to
  depend on the fermion's charge, and a photon passes a neutral fermion. Rule 4's "never pass through each other" then
  holds between fermions, and between a photon and a charge, not for every pair.

**g − 2 needs meetings that see spin** (checked 2026-12-18, particle-probes.md 25).

- **The sketch gives `a = 0` exactly.** Every field step turns spin and momentum by one transformation (§3b,
  `spin_transform`, `field_keeps_spin_angle`): `g = 2` in any field, at every tick. The mirror reads labels only,
  so it is blind to spin. Nothing else acts on a fermion. Measured, `a_e = 1.15965218 × 10⁻³` (Penning trap, to
  about 10⁻¹³, established), with `α/2π = 1.1614 × 10⁻³` its leading part. The sketch is off by 0.116 % in `g`.
- **Not from the surroundings.** With no self field (§3e), the anomaly has to come from other charges. But it is a
  property of the particle: the electron's agrees with quantum electrodynamics in a cavity whose small effects are
  corrected for, the positron's equals the electron's (Dehmelt, about 10⁻¹² in `g`), and the muon's, in a storage
  ring, has the same `α/2π` leading part (all established). Local surroundings cannot give one universal number.
- **From meetings with real photons.** The Gerasimov–Drell–Hearn sum rule (established; checked for the proton at
  Mainz and Bonn) fixes a particle's anomalous moment by its scattering of real photons: `2π²α κ²/m²` equals
  `∫ (σ₃/₂ − σ₁/₂) dν/ν`, the difference between photon and particle spins parallel and antiparallel. Real photons
  meeting a charge are pairs, so this is a pairs-only account with no self-interaction in it. For the electron the
  integral has to come out at about 289 μb (derived from established constants).
- **What the sketch's meetings give.** A spin-blind meeting has `σ₃/₂ = σ₁/₂`, so the integral is zero and `κ = 0`:
  consistent with the field step's `g = 2`, and the same as quantum electrodynamics at tree level, where 2 → 2
  scattering at `g = 2` contributes nothing to the integral (Brodsky and Schmidt, established). In quantum
  electrodynamics the electron's integral comes at the next order, from inelastic meetings, a photon emitted or a
  pair made, and from the corrections to Compton scattering.
- **So two open items are one.** §3a's assumption that meetings read labels only already leaves one Compton angle
  where Klein–Nishina has a spread. `g − 2` is a second, quantitative reason the assumption must go: meetings must
  see the spin `S`, and must have inelastic outcomes. The target is fixed: the spin dependence must integrate to
  about 289 μb.
- **The quiet assumption in this check.** The sum rule rests on a causal forward scattering amplitude and its low
  energy limit. The sketch is deterministic, and its cross sections would be distributions over phases (§5). That
  they obey the sum rule is assumed, not shown.

**What a meeting rule that sees spin must do** (particle-probes.md 25, worked 2026-12-18, not settled).

- **The target is small next to elastic scattering.** With `a = α/2π`, the sum rule's integral is `3α/16π` of the
  Thomson cross section `σ_T = (8π/3)(α/m)²`, about `4.4 × 10⁻⁴ σ_T` (derived). A two-body meeting that sees spin
  has helicity differences of order `σ_T`. If they did not integrate to zero, `κ` would come out about 48 times too
  large, `a ≈ 0.06`, refuted. So the elastic meeting must keep `∫ (σ₃/₂ − σ₁/₂) dν/ν = 0` exactly, however it sees
  spin, as tree-level quantum electrodynamics does at `g = 2`. This binds probe 21's Klein–Nishina spread too: the
  spin dependence that spreads the angles has to integrate to zero.
- **The anomaly is in the inelastic meetings, one power of `α` down.** Photon emission and pair making in a meeting
  occur at rates of order `α σ_T`, the right size. A free charge cannot emit (proved, `no_free_emission`, the reverse
  of `absorb_raises_mass`), so emission needs a meeting or a field to take up the difference.
- **Emission is not yet a rule, and need not be a free one.** For soft photons, how often a kicked charge emits is
  fixed by its charge and the elastic kick alone (Low's theorem, established), and classically by the radiation of
  a sudden change of velocity. So the rate of emission in a mirror meeting should follow from the mirror and the
  same charge `q` as the field step, with nothing added. The helicity difference that makes `g − 2` sits beyond the
  soft limit, where spin enters.
- **The photon has no helicity yet.** `σ₃/₂ − σ₁/₂` compares the photon's spin with the fermion's. A photon here is
  one spinor `φ` with label `φφ†`; its helicity is not in the label. One candidate is the sense in which its phase
  turns, the photon's version of the clock (§5), which interference already makes physical. Not worked out.
- **So probe 25 waits on two definitions:** when a charge emits (particle-probes.md 26), and what a photon's helicity
  is. Then the inelastic integral can be computed against 289 μb.
- **Every channel now keeps an elementary mass.** The field step keeps it (`field_keeps_mass`), and so does the
  mirror. A fixed electron mass is then a consequence, given its initial value. Why every electron has the same value
  is not touched (mass ratios, §7).
- **What it does not give, and where it is at risk.**
  - **Only one angle.** Compton scattering has a spread of angles (Klein–Nishina, established); the mirror gives
    backscatter only. A spread would have to come from what the labels leave out: the electron's spin and clock, or the
    photon arriving as a pattern of spinors that interfere (§4), not one spinor.
  - **Spin is not fixed.** On labels, the CM mirror and a half turn about any axis across the line of motion agree.
    On spinors they differ: the mirror `adj` maps a half to its conjugate (`null_conjSpinor`), keeping spin and
    reversing helicity, while a half turn reverses the transverse spin.
  - **Atoms absorb light** (spectral lines, the photoelectric effect; established), and two-body mirrors never remove
    a photon. A third body in the same meeting does not help with real photons: for future-pointing labels,
    `det (P + K₁ + K₂) − det P` is a sum of nonnegative Minkowski products, positive (derived, as in
    `absorb_raises_mass`). In quantum electrodynamics the third body is the nucleus, through a virtual photon. One
    idea (speculative): if the field is carried by photons (particle-probes.md 19) and is time-symmetric (§3b), the
    advanced half is past-pointing, and a past-pointing photon makes the sum able to vanish, so a bound electron could
    absorb. That is Wheeler and Feynman's absorber theory (established as a formulation of classical
    electrodynamics). Set aside for now: absorption by matter is a property of patterns, not of one meeting, and it
    waits on how optical phonons work (particle-probes.md 22). There opposite charges in a pattern are driven against
    each other by light (established); here that drive would be the field step, which keeps every elementary mass, so
    the energy would go into the pattern's motion and its mass (`absorb_raises_mass` holds for a composite).
  - **Annihilation's two photons** are not fixed by the mirror: splitting `Q` into two null labels is still a choice.
- So "matter interacts every tick with itself or something adjacent" has two readings: every tick, the field turns it;
  sometimes, contact mirrors it. A free particle in no field keeps its label exactly.

**Still open in this channel.**

- **Where `X` comes from**: §3b.
- **Charges and the phase.** `X` scales with the charge. How that matches the type acting as `ζ^q` on the spinors
  (§4) is to be worked out: the phase is the gauge side of the same charge.

## 3b. The field of a source

The field at a particle is computed from the other particles: their labels and their separations from it.

**The shape is the separation as the source sees it.** For a source with label `P` across a separation event `R`,
take the matrix `R · adj P`, where `adj P` is the adjugate (for a Hermitian `P`, its parity mirror
`E − p·σ`).

- Its scalar part is the Minkowski product `R·P`. Its traceless part `T` is the bivector `R ∧ P` (established, the
  standard 2×2 form of the wedge). `T` is the field's shape: its Hermitian part is electric, its anti-Hermitian part
  magnetic.
- **No retardation choice is needed for the shape** (proved, `drift_invariant`; the size is another matter, see
  "The square root" below). Moving the source along its own worldline,
  `R ↦ R + λP`, leaves `T` unchanged, because `P · adj P = det P`, a scalar. So for a source moving uniformly, the
  field does not depend on which of its worldline points is used: past, future or simultaneous. It is
  time-symmetric by construction. That is the same answer the first draft reached in 1+1, now in 3+1.
- **It is a field** (proved, `source_covariant`). Under a Lorentz `A` with `det A = 1`, `T ↦ A·T·A⁻¹`, the way the
  field matrix `X` of §3a transforms.
- **Its size is the rest-frame distance** (proved, `det_tl2`). `−det T = (R·P)² − det R · det P`, which is the
  squared distance from the source, in its rest frame, times its mass squared. It does not depend on the worldline
  point either.
- **At rest it is Coulomb's** (proved, `coulomb`). A source at rest, `P = m`, gives `T = m·(X, Y, Z)·σ`: purely
  electric, along the separation.

**The field.** Dividing by the cube of the distance gives

  `F = 4 q_s · det P · T / (−det T)^(3/2)`,

which at rest is `q_s · r⃗·σ / r³`: the Coulomb field (derived). The 4 is there because `T` is doubled (`tl2`); the
first draft of this formula left it out. `R` runs from the source to the particle. For a uniformly moving source it is the
Liénard–Wiechert velocity field, which is exactly this shape (established). The first draft's 1+1 kernel was the
inverse of the separation, `1/(x − x_q)`. Here it is again the inverse of the separation as the source sees it,
`T⁻¹ = T / (−det T)`, with one more power of distance for one more dimension: `F ∝ T⁻¹ / |T|`.

**Its action.** A particle `p` with charge `q_p` and label `P_p` feels the sum over sources, and one tick `Δt` acts
on its spinors with `X = (q_p · Δt / 4E_p) · Σ F`, where `E_p` is the energy, read from `P_p = E_p + p·σ`, a ring
value. The first draft had `2E_p` here, from the spinor form of the Lorentz force, `dψ/dτ = (q/2m)·F·ψ`, but that
missed the factor 2 in the Cayley step, which is `1 + 2X` to first order.

**The signs are right** (proved, checked 2026-12-18). Write `F = (e + i·b)·σ` (`fieldOf`).

- **It is the Lorentz force.** To first order a tick moves the label by `2(X·P + P·X†)`, and `X·P + P·X†` has energy
  `2 e·p` and momentum `2(E_p·e + p × b)` (proved, `lorentz_force`). With the `X` above that is
  `Δp = q_p Δt (e + v × b)` and `ΔE = q_p Δt e·v`: the Lorentz force and its work, sign for sign (established).
- **Electric is Hermitian, magnetic anti-Hermitian.** A source with label `(E_s, p_s)` across `R = (t, r)` has
  `T = (2(E_s r − t p_s) + 2i (p_s × r))·σ` (proved, `moving_source`). At `t = 0` the electric part is along `r` and
  the magnetic part is `B = v_s × E`, the field of a moving charge in Biot–Savart's sense (established).
- **Like charges repel.** Exactly, not to first order: an electric step `n + a·(r·σ)` on a particle at rest gives it
  momentum `2mna·r`, along the field, and changes its energy only by a positive factor (proved, `electric_push`). With
  the Coulomb shape, `a` has the sign of `q_p q_s`, since `Δt`, `E_p`, `det P_s` and the distance are all positive:
  like charges move apart, unlike charges together.
- **A charge circles the right way.** Exactly: a magnetic step `n + a·(iσ_z)` multiplies the momentum's `p_x + i·p_y`
  by `(n − i·a)²`, keeping `p_z` and scaling energy by `n² + a²` (proved, `magnetic_turn`). So `x̂` goes towards `−ŷ`:
  a positive charge in a field along `+z` turns clockwise seen from `+z`, which is what `q v × B` does. The Cayley
  step is this with `n² − a²` and `2na` in place of `n` and `a`, so its sense is the same while `a < n`: a tick of less
  than a quarter turn of the generator. A coarser tick overshoots the half turn.
- **Parallel currents attract.** Two charges moving along `x`, one at `+y` from the other, are pushed apart by
  `4y(E_p E_s − p_p p_s)` (proved, `parallel_currents`): the magnetic pull takes the momentum product off the electric
  push, as it does between currents (established).

**What is not in the ring yet.**

- **The square root, and how to avoid it** (decided 2026-12-18: avoid it). `(−det T)^(3/2)` has one square root per
  source: in 3D the field goes as `r⃗/r³`, an odd power of the distance. The root is the retardation. The source's
  worldline crosses the light cone where `det (R + λP) = 0` (`cone_quadratic`), and that quadratic's discriminant is
  `−det T` (proved, `cone_discriminant`). Drift invariance lets the field be computed from any point of the worldline,
  and the price is the root that locates the retarded and advanced points. So the "no retardation choice" above holds
  for the shape `T`, not for the size. Evaluated on the light cone, `det R = 0`, the size is a square,
  `−det T = (tr (R · adj P))²` (proved, `null_root_free`), and the field is rational:

    `F = 4q · det P · T / (± tr (R · adj P))³`,

  with the sign telling retarded from advanced. A time-symmetric field is half of each. This is the retarded form of
  Liénard–Wiechert, which has no roots (established). On the lattice it means only null-separated events interact,
  separations that are Pythagorean quadruples like `lightRay`'s `T² = X² + Y² + Z²`, so the field acts along light
  rays (rule 2). Which event pairs those are is the open question; it belongs to the position lattice and radiation
  (particle-probes.md 9 and 10).
- **The radiation field.** Liénard–Wiechert has a second term, from the source's acceleration, falling off as `1/r`.
  `F` here is only the velocity field. The hypothesis that fits the rules: radiation is photons (rule 2), real
  particles emitted when a label changes, not part of the computed field.
- **Which charge**: electric charge `Q`, which the type gives with one more bit (§4, "Electric charge").

## 3c. The internal clock

Rule 3 says matter "interacts with itself every tick". Until now nothing gave that a form: a free particle kept its
label and nothing moved. What moves is the part the label forgets.

**The label does not fix its halves.** Write the halves as the columns of one matrix, `H = [ψ χ]`. The label is
`P = H·H†` and the coupling is `c = det H` (proved, `momentum_eq`, `coupling_eq`). Mixing the halves from the right,
`H ↦ H·W`, gives `P ↦ H·(W·W†)·H†` and `c ↦ c · det W`.

- **Every scaled unitary keeps the label.** If `W·W† = s`, the label becomes `s·P`, the same label kept as a pair
  (proved, `mix_keeps_label`, `mix_coupling`).
- **Only those keep it.** For a massive label, if mixing keeps `P` up to `s`, then `W·W† = s` (proved,
  `label_fixes_halves`). So the label is the halves taken up to exactly U(2), kept as pairs. That U(2) is the residual
  the quotient `H ↦ H·H†` drops, as the phase of §4 is the residual of `ψ ↦ ψψ†`.
- **It is internal.** A Lorentz `A` acts on the halves from the left and the mixing from the right, so the two commute
  (proved, `lorentz_commutes`). Every observer sees the same mixing.

**One tick of self-interaction is a mixing.** It is the same Cayley-style step as the field's (§3a), on the
which-half index in place of spacetime: `W = n + G` with `G` traceless and anti-Hermitian. Then
`W·W† = det W = n² + det G`, a real scale (proved, `tick_unitary`, `tick_det`), and the step is exact over the ring.
The algebra allows the whole U(2). What a particle may use of it is settled by chirality, next.

### Chirality: the second half is the right half, conjugated

In Dirac's theory the left half turns by `A` and the right half by `(A†)⁻¹`. The sketch turns both by `A`. The two
agree, with nothing added:

- **The sketch's second half is the right half conjugated**, `χ = ε·ψ̄_R` (`ε` the quarter turn `[0, 1; −1, 0]`). For
  every `A`, `A·(ε v̄) = ε·(adj(A†)·v)` (proved, `right_half`), and `adj(A†) = (A†)⁻¹` when `det A = 1` (proved,
  `right_law`). So a right half turned by `(A†)⁻¹` is, conjugated, a half turned by `A`. This is the standard
  two-component form of a Dirac fermion (established): every Weyl half written as left-handed.
- **Its reading is the mirror.** `(ε v̄)(ε v̄)† = adj(v v†)` (proved, `null_conjSpinor`): the conjugated half's null
  matrix is the right half's own, seen through the parity mirror `adj` of §3b. The mirror is already inside the
  sketch, so the mixing needs no extra `adj`.
- **The Dirac equation is an identity of the label.** With `ψ_R = ε χ̄`, every label satisfies
  `P·ψ_R = c̄·ψ_L` and `adj P·ψ_L = c·ψ_R` (proved, `dirac_right`, `dirac_left`). That is the momentum-space Dirac
  equation, `p·σ ψ_R = m ψ_L` and `p·σ̄ ψ_L = m ψ_R`, with the coupling as the mass. It is not imposed: any two
  halves satisfy it for the label they make. (It is a Fierz identity of Dirac spinors, established. With
  `mass_eq_coupling` it is the pair `J² = σ² + ω²` and `J̸ψ = (σ + iγ⁵ω)ψ`, where `c = σ + iω` up to a phase
  convention.)

**What the residual U(2) is, half by half.**

- **A vector phase is `(u, ū)`.** A phase `u` on both of Dirac's halves acts on the sketch's halves as `(u, ū)`, and
  keeps the coupling (proved, `vector_phase`). Every charge acts this way: electric charge, `3(B − L)`, the type
  phase `ζ^q` of §4. So does a free particle's time evolution: a positive-energy state at rest goes `e^(−imt)` on both
  of Dirac's halves (established). **De Broglie's clock is the vector phase.** It is invisible to the label, to the
  coupling and to each half's reading, and only a second state, compared with it, can see it.
- **A common phase `(u, u)` is the axial rotation.** It turns the coupling by `u²` (proved, `axial_phase`). The coupling's
  phase is the Yvon–Takabayasi angle `β` (established, in Hestenes's reading of the Dirac spinor), and a free plane
  wave keeps it: `β = 0` for a particle, `π` for the negative-energy solution. So the first draft's "clock" is
  the axial phase, not the clock.
- **The off-diagonal part turns a particle toward its conjugate.** It mixes `ψ_L` with `ε ψ̄_R`, the conjugate's left
  half, which carries every charge with the opposite sign. A mixing that commutes with a charge phase `(u, ū)`,
  `u ≠ ū`, is diagonal (proved, `charge_forbids_mixing`). So for any fermion with a conserved complex phase, the
  halves cannot mix. `one_half_moves` is exact, but it is a particle–antiparticle mixing, not zitterbewegung.
- **Only real phases allow it.** Mixing needs every conserved phase real. On the table, every fermion carries
  `3(B − L) ≠ 0`, so it needs `B − L` broken by 2, which is a Majorana mass (established: a Majorana neutrino mass
  breaks lepton number by 2). The sketch puts the Majorana question in one place: the off-diagonal part of the tick.

**What this does to the earlier reading.** The first draft of this section read the traceless part of the tick as
zitterbewegung, and the common phase as de Broglie's clock. Both were wrong, and chirality corrects them. For a
charged fermion the tick is diagonal: the vector clock, which nothing reads, and the axial phase, which a free
particle keeps. A free charged particle's halves do not move. That agrees with §4: nothing blinks, and the quantum
picture of `T` jumping at the mass rate is a reading, not a motion. Rule 3's "interacts with itself every tick" is,
for a free particle, its clock advancing.

**What rung 1 does to this reading** (2026-12-19, [units-and-readings.md](units-and-readings.md), `TessWalk.lean`).
The Dirac walk of the baseline has a mass that mixes the halves of a charged fermion, and nothing above forbids it.
In this section's variables, `χ = ψ̄_R`, that mass is not linear over `ℤ[i]`, so it is no mixing `[ψ χ]·W`
(`sketch_not_linear`). It still keeps every charge (`sketch_charge`), and on a particle at rest it is the vector
clock `(u, ū)` (`sketch_rest`). So `charge_forbids_mixing` is right about the linear mixings, which are Majorana. But
the Dirac mass lies outside them, in the conjugation. "A free charged particle's halves do not move" holds at rest,
not in motion.

**Still open.**

- **Zitterbewegung.** In Dirac's theory it is interference between the positive-energy and negative-energy
  solutions, which here are two labels, with coupling `c` and `−c`, not one. A single label has none. Free-electron
  zitterbewegung has never been observed directly (established; it has been seen only in simulators). Whether the
  sketch has it at all, as a pair of labels, is open.
- **What moves the axial phase.** A free particle keeps `β`. The Higgs coupling of §4 is the candidate for what turns
  it, and with it the trading of `T` between halves. Nothing here proves that.
- **Periodicity of the clock.** A vector phase `(w/w̄, w̄/w)` per tick is exact at any angle the ring allows. Over
  ℤ[ζ₁₂] a 30° tick closes in 12. Whether the clock's period is the tick of §6 is open. A clock
  that closes is Clifford-like, and one that never closes is magic (§3d).
- **The group's shape.** U(2) is the shape of the electroweak group, but this one does not survive as a match: for a
  charged particle only its diagonal torus, vector times axial, is allowed, and the SU(2) part is particle–conjugate
  mixing. The electroweak SU(2) acts on doublets of one chirality, which the sketch does not yet have.

## 3d. Clifford and magic: the scale of a turn

Read as gates on one qubit, the sketch's exact turns are scaled unitaries, `W·W† = s`, kept as pairs. Quantum
computing sorts gates into Clifford gates, which a classical machine simulates efficiently (Gottesman–Knill,
established), and the rest, whose resource is called magic. In the sketch the scale does the sorting.

- **Scale 1 is the lattice's own symmetries.** Every entry of a `W` with `W·W† = 1` is `0`, `±1` or `±i` (proved,
  `unit_scale_entries`). There are finitely many: the Pauli and phase gates and swaps, which carry the lattice to
  itself with no remainder.
- **Scale 2 is Hadamard.** `[1, 1; 1, −1]` has scale 2 and swaps `X` and `Z` (proved, `hadamard_clifford`). It is
  Clifford: a power of 2 in the scale stays inside.
- **Scale 5 is magic.** The internal clock's tick `2 + G` (§3c) takes `X` to `[−4, 3; 3, 4]`, which is no multiple
  of any Pauli (proved, `tick5_not_clifford`), so it is not Clifford. As a gate it is `(2 − iY)/√5 = −i·Y·V`, a
  Pauli times the V gate `V = (1 + 2iY)/√5`. The V gates together with the Clifford gates are universal
  (established: Bocharov, Gurevich and Svore's V basis), so this tick plays the role the `T` gate plays in the
  usual Clifford + T, with 5 where `T` has `√2`.
- **And it never closes.** No power of the scale-5 tick is a scalar (proved, `tick5_never_closes`). Its eigenvalues
  are `2 ± i`, Gaussian primes that are not associates. In `ZMod 5`, with `i ↦ 2`, `2 − i` becomes 0 and `2 + i`
  becomes 4, so `(2 + i)ᵏ = (2 − i)ᵏ` would read `4ᵏ = 0`.

**Where magic comes from** (hypothesis, from these cases). A turn is magic when its scale has an odd prime in it.
Such a turn is exact as a pair, but it never lands on the lattice again: the remainder is carried forever. Clifford
turns are the ones whose remainder closes. That answers, for the sketch, the question CliffordMachine left open about
`T`, a phase between lattice points (`t_not_pauli`): the phase between lattice points is a pair `w/w̄` with `w` a
Gaussian prime.

- **The field is generically magic.** The field's Cayley step `(1 + X)²` (§3a) has scale `|1 + det X|²`, which in
  general has odd primes in it. Clifford dynamics is the special case of a field that turns by lattice angles.
- **The clock's periodicity is the same question** (§3c). A clock that closes on the lattice is Clifford-like; one
  that turns by `2·arctan(1/2)` per tick never closes, and is magic.
- **The ring holds a second kind.** ℤ[ζ₁₂] was chosen to hold both `i` and `ζ₃` (§1). Powers of `i` are qubit
  Clifford phases and powers of `ω = ζ₃` are qutrit Clifford phases, but `diag(1, ζ₁₂)` is not a qubit Clifford gate:
  a finite-order magic where the 2-structure and the 3-structure meet. A quark's type phase `ζ` sits there. That is
  suggestive and nothing more.

**What rung 1 does to this hypothesis** (2026-12-19, [units-and-readings.md](units-and-readings.md)). The odd prime
sorts one particle read as a qubit (`DiracWalk.massCoin_clifford`). For many fermions the free step is a matchgate
circuit at every angle and classically cheap whatever its scale. There the boundary is the interaction: the on-site
meeting leaves the matchgate class exactly when its phase `χ ≠ 0` (`ThirringWalk.thirring_matchgate_iff`).

**Why it matters for the reading of quantum mechanics** (hypothesis). In the substrate, magic is cheap: one
particle turned by `(2 + i)/(2 − i)` is plain Gaussian arithmetic, exact and deterministic. The cost quantum
computing attaches to magic, a stabilizer rank growing exponentially in the number of non-Clifford gates
(established, Bravyi–Gosset), is a cost of tracking superpositions. So the hardness belongs to the reading, not to
the process, and where it enters is the question of interference: whether particles that meet add spinors, which
keeps every branch's clock, or labels, which drops them.

## 3e. Patterns of opposite charges: the optical mode

Absorption by matter is a property of patterns (§3a), and it waits on how optical phonons work (particle-probes.md
22). In a crystal an optical phonon is a vibration in which neighbouring opposite charges move against each other;
it carries a dipole, so light drives it (the reststrahlen band, phonon-polaritons; established). What the rules
already give, and what they do not:

**The antiphase mode needs no new rule** (derived; not yet a run).

- Opposite charges attract (`electric_push`, §3b). When they meet they are mirrored (§3a), and in their
  centre-of-momentum frame the mirror reverses both momenta (`mirror_rest`). So the pair flies apart, the field
  slows it, and it falls back: it bounces against itself with its centre fixed.
- Moving along its own axis, the pair feels no magnetic part: a source moving along the line to the particle has
  `B = 0` (proved, `collinear_no_magnetic`). The bounce stays electric and on its axis.
- **Light drives only the relative motion.** A uniform field, which is what light is across a pattern much smaller
  than its wavelength, pushes opposite charges at rest by opposite momenta, with no net push on the centre (proved,
  `neutral_no_net_push`). The centre is what acoustic modes move; light does not drive them, and it does drive the
  antiphase one (established for crystals at long wavelength).
- **Not yet a harmonic mode.** Two charges alone have no separation of balance, only the bounce, whose period depends
  on its amplitude. A crystal's optical phonon is near-harmonic about a balance set by many neighbours, attraction
  from opposite charges and repulsion from like ones. That needs a pattern of several charges and the dynamics of
  §3 run on the lattice (particle-probes.md 10, 13).

**The energy ledger: a pattern of labels is never lighter than its parts.**

- In 1+1, two future labels of masses `m₁` and `m₂` sum to a label of mass at least `m₁ + m₂` (proved,
  `composite_heavier`); in 3+1 it is the reverse triangle inequality for future timelike vectors (established).
  Photon labels are future too, so adding field photons cannot take a pattern below its parts' labels; what can make
  it lighter is the field's own labels being smaller together than apart.
- Bound patterns are lighter than their parts: hydrogen by 13.6 eV, the deuteron by 2.2 MeV (established). So a
  pattern's mass cannot be the sum of its fermions' labels alone, and §3's "combining adds labels" gives only positive
  binding (as in the proton, where it is right).
- **What makes it lighter: the shared part of the fields.** Fields add as spinors, and the label of a sum carries
  a cross term (`photons_interfere`). For opposite charges it is negative: classical electrostatics' interaction
  energy, `∫ E₁·E₂ = q₁q₂/r` (established), read as a cross term. The pattern is lighter than its free parts, and the
  difference leaves as the kinetic energy of the fall, radiated as photons (hydrogen forming emits 13.6 eV in all,
  established). The cross term is not a label of its own: it is never a massive future label (`cross_det`, below),
  so `composite_heavier` does not bind it.
- **The computed field has no ledger.** Two opposite charges falling together both gain energy: the first-order
  change is `2 e·p` for each (`lorentz_force`), positive for both. With the field computed from the sources (§3b),
  nothing loses that energy. The cross term is what must hold it.

**A charge has no field of its own: only pairs share one** (derived 2026-12-18, particle-probes.md 23 and 24;
correcting an earlier "a measured mass includes its field").

- **What was assumed.** The earlier derivation said: falling charges gain energy, so the field holds energy, so a
  charge's measured mass includes its own field. The quiet step was that each charge has a field of its own, whose
  energy `∫E₁²` exists without any other charge. That self term led straight to trouble: a Coulomb self field holds
  `αħc/2a` outside radius `a`, the electron's whole mass at about 1.4 fm, while the electron is pointlike to
  `10⁻¹⁸ m` and scattering sees Coulomb's force far inside the Compton wavelength (Møller, Bhabha; established). No
  cutoff by the halves survives that (`field_from_coupling`, `null_source_no_field` still hold: the Coulomb field
  is the coupled halves', not either half's).
- **What the field step already does.** §3b computes the field at a particle from the other sources only. That is
  direct interaction between pairs, the form of Wheeler and Feynman's electrodynamics, in which no charge acts on
  itself (established as a classical theory). The sketch never had a self field; §3e's derivation added one.
- **The ledger without a self term.** Two charges' energy is their labels plus their shared part, the cross term.
  The cross term is spacelike or null, never a particle: `det (ψχ† + χψ†) = −c·c̄` (proved, `cross_det`). Its
  energy can be negative: opposite spinors share a past light ray (proved, `cross_opposite`). So it can hold the
  energy the falling pair gains, going more negative as they approach, with the total kept. That the exchanged
  momentum in a static force is spacelike matches the photon exchanged in Coulomb scattering (established).
- **The four requirements of particle-probes.md 24, met.** (1) Coulomb's force between charges at every distance:
  §3b's pairwise field, unchanged. (2) No self energy to exceed the mass: there is none. (3) Radiation is emitted
  photons, real labels; their energy is their label, independent of this. (4) A free charge's mass is its coupling
  alone, the same anywhere; what changes with surroundings is the pair energies, as potential energy, not mass.
- **What it gives up, and the risks.**
  - The bare mass is the whole mass. `bare_mass_nonneg` and `field_within_mass` stay true, but nothing now needs
    them.
  - Quantum electrodynamics attributes the Lamb shift, the electron's anomalous magnetic moment and spontaneous
    emission to a charge's interaction with its own field (established, and among the best-tested numbers in
    physics). A theory with no self-interaction has to find them elsewhere. Direct-action electrodynamics attributes
    them to the response of all other charges, the absorber (Hoyle and Narlikar, Davies; a minority view, not
    checked here). This is the sharp test: `g − 2` from pairs only.
  - Wheeler and Feynman needed the advanced half of the field and a complete absorber for radiation reaction. Here a
    radiating charge recoils from the photons it emits, by the ledger, so neither is assumed (set aside in §3a). When
    an accelerating charge emits is not yet a rule.
  - How the cross term rides on the lattice, whose photons it belongs to and how it moves, is not yet said.

**Still open.** Where the driving photon's label ends up; whether a pattern's mode energies come out discrete, which
would be where quanta come from (one guess: on an exact lattice a bounce is periodic only when it closes exactly,
and closing may select energies; nothing here shows it); and what holds a pattern of more than two charges.

## 3f. A photon's direction: its height comes from its history

A photon moves one lattice unit per tick along `(X, Y, Z)/T`, `T² = X² + Y² + Z²`, a rational point on the sphere,
and lands on a lattice point every `T` ticks, `T` its height after common factors (particle-probes.md 19). Rational
directions leave holes around simple ones, so something must make heights large enough that no pattern of rays shows
(the lamp test).

- **Not the spinor's size.** If a label's integer size were energy in the lattice's momentum unit `ħc/a`, a 2 eV
  photon would need `a ≳ 100 nm` to have one unit, and a radio photon tens of centimetres (derived from `ħc ≈ 197 eV·nm`).
  If the unit were a free energy scale below every photon seen, that scale would be an unforced input.
- **Labels are pairs.** Every label in the sketch is already kept over its scale (the field step's `|1 + det X|²`, the
  mirror's `det Q`). Physical energy-momentum is the label over its scale, and the integer size alone carries nothing:
  a scalar on the spinor changes the scale and not the direction (proved, `null_scale`). So energy and direction
  height are independent.
- **The height comes from the history** (derived, with one worked case). Every exact step multiplies sizes: the
  field step sends `P` to `A·P·A†`, the mirror sends `K` to `Q·adj K·Q`. A photon along an axis, height 1, mirrored
  off an electron with label `(5, 3, 0, 0)` leaves along `(15, 0, −8)/17`, height 17 (proved,
  `mirror_raises_height`). Light from a lamp comes from matter that has met things countless times, so its heights
  are astronomically large and the holes lie far below any resolution: it passes the lamp test with no rule added
  (argued, not proved). Nothing has to set the height; it is what the photon has met.
- **It can come back down.** The mirror is reversible (`mirror_twice`), so a history run backward lowers heights
  again. Low heights are not forbidden, only improbable after a long history.
- **What it does to probe 20.** The CMB was last scattered after many scatterings, so on this rule its heights are
  large like any light's, and the hypothesis that it alone shows the lattice loses its mechanism, unless the early
  universe's heights were small and something kept them small. Weakened, not refuted.
- **Redshift** would act on the scale, not the height, if expansion is a scaling of labels. The sketch does not
  define expansion.
- **A quiet issue for occupancy.** With large heights, photons and moving particles spend almost every tick between
  lattice points: positions are pairs too (§3's "carried exactly"). One fermion per site (§4) and "meeting" then need
  saying for positions between sites: particle-probes.md 10.
- **What carries the static field** is answered in §3e: pairs share it, and no charge has one of its own.

## 3g. Emission: a kick radiates, and the radiation interferes

A free charge cannot emit (`no_free_emission`), so emission happens when something changes a charge's label: a
meeting or a field (particle-probes.md 26).

- **The rule tried.** Whenever a charge's label changes from `P` to `P'`, it emits in each light direction `K` the
  amplitude `q·(P'/(P'·K) − P/(P·K))`, and the amplitudes of all its kicks add as spinors, since photons interfere
  (§0, `photons_interfere`). Nothing is chosen beyond that: the amplitude uses only the kick and the charge, the
  same `q` as the field step.
- **It is a real photon.** Cleared of denominators, the amplitude is `J = (P·K)·P' − (P'·K)·P`, and `J·K = 0` (proved,
  `kick_transverse`): it is transverse, as a photon's polarization must be. That holds because the same charge
  enters before and after: charge is kept. No kick, no emission.
- **One kick gives Low's spectrum.** For a single sudden kick the amplitude is Low's soft factor, by construction,
  so a mirror meeting radiates the soft spectrum quantum electrodynamics gives for Compton scattering with soft
  photons emitted (established).
- **Many small kicks give Larmor.** A field step is a small kick every tick. At frequencies low against the tick
  rate the amplitudes keep one phase and telescope to the net kick's (proved, `kicks_telescope`): uniform motion,
  with no net kick, radiates nothing. With the phases `e^{ik·x}` of where each kick happens, the sum is the classical
  radiation integral of the charge's path, whose power is Larmor's `(2/3) q² a²` (Jackson; established). So one
  rule covers both, and radiation reaction is the recoil from what is emitted (§3e). That the lattice sum reaches
  the continuum integral is not shown here.
- **Helicity.** A field squares to `((e + ib)·(e + ib))·1` (proved, `field_square`). A radiation field has
  `|e| = |b|` and `e ⊥ b`, so its square is zero: it is a single spinor squared, `φφ` with `φ` along the light ray
  (Penrose's null field, established). Its helicity is the sense in which that spinor's phase turns: `e + ib` turns
  one way for one circular polarization and the other way for the other (the Riemann–Silberstein form,
  established). This settles which spinor carries a photon's helicity; how its phase turns tick by tick is part of
  the next item.
- **Quanta.** The rule gives a classical amplitude. Counted as photons of energy `ħω`, which §3h derives, it gives
  the soft-photon count, the frequencies a pattern radiates, and the inelastic integral of particle-probes.md 25;
  none of these is computed yet.

## 3h. A photon's energy and its frequency: one constant, forced

`E = ħω` (and `p = ħk`) is not added here; it follows from two conservation laws the sketch already has, given one
property of each particle's phase (particle-probes.md 27, 2026-12-18).

- **Two things are kept in every meeting.** Labels, by rule (§3). And phase gradients: the rule is the same at every
  lattice site, so a pattern's phases match across a meeting for every shift of it, and the wave vectors add up
  (Noether's theorem on a lattice: crystal momentum, kept modulo the reciprocal lattice; established).
- **For each particle the two are parallel.** A photon's spinor is fixed in free flight, so its phase is constant
  along its own ray: its wave vector `k` is orthogonal to its label `K`. Its phase pattern moves at the speed of
  light, so `k` is null too. Two light rays are orthogonal only when parallel: their product is `|det[ψ φ]|²`
  (proved, `null_mink`). So `k = μ·K`. For a fermion at rest nothing picks a direction, so its phase gradient is
  along the time axis, parallel to its label; a boost carries both alike.
- **One ratio for all.** In a meeting where both are kept and the photon is turned, the photon's ratio equals the
  electron's, before and after (proved, `one_ratio`). Every species that meets light is tied the same way. So one
  constant `μ = 1/ħ` runs through everything, and `E = ħω`. Its value is the unit that turns labels into phases, a
  convention once it is universal.
- **What it says about the clock.** A fermion at rest must turn its phase at `m c²/ħ` per unit time: the de Broglie
  rate, which neutron and atom interferometry confirm (established). That is the halves' common phase, the one
  interference sees (`interference_sees_phase`), turning the coupling `c` by twice that. The clock of §5, `(u, ū)`,
  turns the halves oppositely, about the spin; whether its rate is tied to the mass too is not settled here. On the
  lattice the turn per tick is an exact rational rotation, a Cayley turn like the field step's, with no root.
- **Where it must fail.** Labels are integers without bound; phase gradients on a lattice are only defined modulo
  the reciprocal lattice, so they are bounded by `π/a`. So `p = ħk` cannot hold to the lattice scale: near
  `ħcπ/a` a photon's speed must depend on its energy. Gamma-ray bursts bound any such dependence (established),
  which bounds `a`, alongside the isotropy bound (particle-probes.md 15). A prediction, with its size set by `a`.
- **Quiet assumptions.** That a photon's phase pattern moves at the speed of light, which is what free flight at one
  site per tick suggests for each ray but which a pattern of many rays has to show. And that the meetings which tie
  species together exist for every species: a neutrino, which does not meet light (§3a), is tied only through the
  weak meetings, which the sketch does not have yet.
- **What it unblocks.** The emission amplitude of §3g can now be counted in photons of energy `ħω`: the soft count,
  the frequencies a pattern radiates, and the inelastic integral of particle-probes.md 25.

## 4. The type is a phase

A particle's type is an integer `q`, acting on its spinors as `ζ^q` (proved, `Charge12.lean`). On the Standard Model
fermions, `q = 3(B − L)`: quarks 1, leptons −3.

| power | value | meaning |
|---|---|---|
| `ζ²` | `1 + ζ₃` | the H1′ unit |
| `ζ³` | `i` | the vector phase the lattice gauges |
| `ζ⁴` | `ω` | color's center: triality |
| `ζ⁶` | `−1` | the spinor sign: fermion parity |

- **Derived, not assigned** ([charges.md](charges.md)). Anomaly cancellation on one generation leaves a lattice of
  charges. Asking that the charge survive the fermion masses leaves the multiples of `3(B − L)`. Mod 3 that is
  triality, mod 2 fermion parity, and the 3 is the number of colors.
- **The energy-momentum forgets the type.** For any phase `u` with `u·ū = 1`, `(uψ)(uψ)† = ψψ†` (proved,
  `phase_invisible`). The charge sits in exactly the part of the spinor that the quotient `ψ ↦ ψψ†` drops: the label
  holds energy-momentum, and the residual holds the type. Over the Gaussian integers that covers four phases; with
  spinors over `ℤ[ζ₁₂]` it covers all twelve `ζ^q` (proved, `phase_invisible12`), and the mass is still the coupling
  and the label still an event (`mass_eq_coupling12`, `momentum_transform12`), and massless still means parallel
  halves, because `ℤ[ζ₁₂]` has no zero divisors (`massless_iff12`). Each lemma is proved once for every
  commutative ring with a conjugation (`nullR`, `mass_eq_couplingR`, `phase_invisibleR`); the Gaussian ones are
  instances of it.
- **Mass and charge are linked.** With a mass present, only phases acting the same on both halves keep the
  dynamics (proved, `VectorLike.lean`). A massive particle couples its halves, so its charge has to act on them
  alike. "Alike" is on Dirac's halves; on the sketch's halves, whose second is conjugated, it is `(u, ū)`, which
  keeps the coupling (§3c, `vector_phase`).
- **The field couples through the same power.** On the lattice, a particle of type `q` hops with `U^q` on one
  ℤ[ζ₁₂] link field (proved, `Lattice12.lean`). A quark sees a flux of `ζ` per square, and a lepton `ζ⁹ = −i`.

### Electric charge: the type and one bit

The type phase `3(B − L)` is one integer per field, and electric charge `Q = T₃ + Y` cannot be: it differs between
the two members of a doublet. That is why the anomaly lattice of [charges.md](charges.md), which gives one charge per
field, contains `B − L` and hypercharge but not `Q`.

Adding one bit is enough. Let `s = ±1` say which member a fermion is, up (`u`, `ν`) or down (`d`, `e`). Then on
every Dirac fermion of a generation

  `6Q = 3(B − L) + 3s`

on both halves (proved, `charge_from_type`, on `SpinSign.lean`'s table): the left half as a doublet member,
`6Y + 3s`, and the right half as a singlet, `6Y`, agree.

- **The charge is vector-like.** Both halves carry the same `s` and the same `Q`, so the mass coupling of §2, which
  binds the halves, conserves it, as `VectorLike.lean` requires of a charge massive fermions keep. This is the
  left–right symmetric reading `Q = T₃L + T₃R + (B − L)/2` (established), in which a right-handed singlet's `s` is
  its `T₃R`.
- **Its phase is an Eisenstein unit.** `6Q` is always even on fermions (proved, same check), and
  `ζ^(6Q) = ζ^(3(B − L)) · i^s`: the type phase times the Gaussian unit `±i`. Gaussian and Eisenstein meet here, as
  they did in choosing the ring.
- **The weak interaction flips the bit.** A `W` turns up into down and changes `6Q` by `±6`, multiplying the charge
  phase by `ζ⁶ = −1` (derived).
- **Fermions only.** The Higgs breaks the formula: with `B − L = 0`, `3s = ±3` but its members have `6Q = 6` and `0`.

So a particle's type is `(3(B − L), s)`: an integer and a bit, and the bit is itself a charge, `T` (next).
The field of §3b couples through `Q`, which these two give; triality and fermion parity come from the first alone.

### The bit is a charge, and its values are a quotient

The bit `s` is not an extra input. It is `T = (3(B − L) − 6Y)/3`, the second generator of the anomaly-free lattice
([charges.md](charges.md), `Anomaly.lean`). On every field of the table, `T ∈ {−1, 0, +1}` (proved, `t_ternary`):

| field | `T` |
|---|---|
| `u_R`, `ν_R` | −1 |
| `d_R`, `e_R` | +1 |
| `Q_L`, `L_L` (left doublets) | 0 |
| `H` (Higgs) | −1 (its conjugate +1) |
| gauge bosons | 0 |

On every Dirac fermion, `T = 0` on the left half and `T = −s` on the right half (proved, `t_is_bit`). So
`6Q = 3(B − L) − 3T_R`, and on the right half that is its hypercharge. In the left–right reading `T = −2T₃R`
(established).

**How the bit reaches the left half.** The left halves are doublets with `T = 0`, so the bit cannot be their own
charge. It comes through the mass coupling, which in the Standard Model is the Higgs (established): down-type fermions
(`d`, `e`) get mass through `H`, with `T = −1`, cancelling the right half's `+1`; up-type (`u`, `ν`) through its
conjugate, with `T = +1`. The bit is the sign of the `T` that the coupling of the halves carries. The balance holds
in every charge at once: on every Dirac fermion, `6Y`, `T` and `3(B − L)` of the left half are the right half's plus
the Higgs's (or its conjugate's), and the Higgs member the coupling uses is neutral, `6Q = 0`, so electric charge
passes through unchanged (proved, `mass_keeps_charge`).

**When `T` changes, in the quantum reading.**

- **Between 0 and ±1, at every chirality flip.** A massive fermion turns between its left and right halves at the
  mass rate, `2mc²/ℏ` (zitterbewegung, established), and its `T` goes `0, ±1, 0, ±1, …`, with the Higgs vacuum
  lending and absorbing the difference. That is why the Higgs breaks `T`. A massless fermion never flips, and its `T`
  is constant. This is rule 3's "interacts with itself every tick": the particle trading `T` with the vacuum.
- **In sign, only through the weak interaction.** The `W` couples only to left halves, where `T = 0`, so `+1 → −1`
  takes three steps: `d_R (+1) → d_L (0)` through `H`, `d_L → u_L` through the `W` (the doublet member changes), and
  `u_L → u_R (−1)` through the conjugate Higgs. The sign of `T` records flavor; its size records which half.
- **Under charge conjugation**, to `−T`.

**That blinking is a quotient.** Asking a particle for its `T` means projecting it onto one half, with the idempotents
`e± = (1 ± j)/2` (`γ⁵` in Dirac's terms), and reading that half's charge. In the unquotiented state of §2, a massive
particle is `ψψ† + χχ†`, both halves present at once, all the time. Nothing blinks. The quantum picture of `T` jumping
at the mass rate is that two-half state read one half at a time, and the rate is the coupling between the halves,
the mass, turned into an oscillation by the reading. The definition of `T` holds a second, plainer quotient: the
division by 3, whose unquotiented form `3T` the table keeps.

So **values imported from quantum mechanics are readings of one half** (hypothesis, as a working rule). The state
holds both halves and their coupling.

**The unquotiented type is a pair.** A fermion carries `(T_L, T_R) = (0, −s)`, both components at once.

- **Empty is `(0, 0)`** (hypothesis). Every fermion's right half carries ±1, so a fermion's pair is never `(0, 0)`,
  and a particle is a site whose pair is not zero. The single value `T` cannot mark occupancy, because a left-handed
  electron and an empty site both read `T = 0`; the pair can.
- **It predicts right-handed neutrinos.** A fermion with only a left half would read as empty. With `ν_R` in the
  table, as here, every fermion has a right half. Right-handed neutrinos are allowed and suggested by neutrino masses,
  not established.
- **Why not `3(B − L)` instead.** It is also nonzero on every fermion and zero on every boson, and conserved. But a
  proton (`+1` in each color) and an electron (`−3`) would sum to zero on one site and annihilate, and hydrogen is
  stable: that needs baryon and lepton number conserved separately. `T` was ruled out as a single occupancy value for
  the other reasons above: left halves read 0, the Higgs vacuum is full of it, and it is not conserved.
- **Ternary sites** (hypothesis, after the automaton on ℤ[ζ₁₂]; refuted 2026-12-18 by the hydrogen test, see below).
  If each component of a site's pair is a balanced ternary value, a site cannot hold two of the same, a Pauli-like
  exclusion from the range alone, and two particles meeting combine when the sums stay in range and reflect when they
  would not.

**A site holds one fermion** (checked against hydrogen, `Occupancy.lean`; particle-probes.md 6). Write a fermion's type
in five components: three color slots summing to `3(B − L)` (probe 11), then `(T_L, T_R)`; an antiparticle is the
negative, and `6Q = 3(B − L) − 3T_R` gives the table's charges (`charges`). Rule A, the ternary rule above: sum the
values; zero annihilates, in range combines, out of range reflects.

- **On `(T_L, T_R)` alone it fails at once.** The pair cannot tell an electron from a down quark or a neutrino from an
  up quark, so an electron and an up quark sum to `(0, 0)` and annihilate though their charges `−1` and `2/3` do not
  cancel (`electron_up_annihilate`, `electron_up_charge`), and an electron and a neutrino annihilate too.
- **On the full type it passes every meeting of two elementary fermions.** They sum to zero exactly when they are
  conjugates (`zero_iff_conj`), so `e⁺e⁻` annihilates.
- **It fails on hydrogen.** Combining builds a proton on one site (`proton_builds`), and hydrogen is zero in every
  component (`hydrogen_neutral`), so the proton and electron annihilate (`hydrogen_annihilates`). No rule that sums
  charges on one site can avoid this. Hydrogen is neutral in `3(B − L)`, `T`, `Q` and color. Baryon and lepton number
  taken apart would separate it from the vacuum, but they are not in the anomaly-free lattice: `B + L` is anomalous
  (established, violated by electroweak sphalerons), so adding them would be unforced bits.

**What failed was combining, so drop it.** One elementary fermion sits on a site (§5: an elementary particle sits on a
site, and larger objects are composites held together by their parts' fields). Two fermions that meet annihilate when
their types sum to zero and reflect otherwise (`meetOne`): rule 4, with the type sum deciding. A first draft kept
combining and made a site hold a list of fermions, which raised one question per case (which pair cancels, what a
leftover does, how energy divides). Those are not decisions to make: with one fermion per site each is settled by the
dynamics.

- **Annihilation is exactly particle with antiparticle** (`annihilate_iff_conj`), and nothing combines
  (`never_combine`).
- **Hydrogen is stable.** The electron never meets the proton as a whole, only its quarks, and reflects off each
  (`hydrogen_stable`).
- **Partial annihilation emerges.** In `π⁻ p`, the only meeting that annihilates is the pion's `ū` with the proton's
  `u` of the same color (`pion_capture`), and what is left, each on its own site, is a neutron's content, one quark of
  each color (`leftover`): radiative pion capture, `π⁻ p → n γ` (established). Nothing says "the rest stays": the
  rest was never on the annihilating sites. Which pair meets is set by positions and motion. Each constituent has its
  own label, so an annihilating pair's labels split into photons by §3's rule.
- **Color is met, not chosen.** A pion whose `ū` has a color the proton has no `u` of has no channel
  (`pion_other_color`). Whether capture always finds its channel depends on how the quarks move inside the hadrons.
- **Exclusion is per site, so two per orbital must emerge.** An orbital is a pattern over many sites, and two
  electrons with opposite spins share one. Spin is the clock's sense about `S` (§5, `clock_opposite`), so the clocks
  are where that has to come from.
- **Electron capture is a label question.** `e⁻ + u` has exactly the type of `d + ν` (`capture_type`), electron
  capture, `e⁻ p → n ν` (established). Hydrogen is below its threshold, so if the sketch has it, it is in the
  dynamics, not in the meeting rule.
- **Photons are not fermions.** They do not occupy sites one at a time: photons on one site add as spinors, and the
  label of the sum has the cross term `ψχ† + χψ†` (proved, `photons_interfere`). That is interference. It sees the
  relative phase each label forgets: turning one photon by `−1` leaves its label alone and reverses the cross term
  (proved, `interference_sees_phase`). The phase of §4 and the clock of §3c are invisible to one label and visible to
  two, as §3c said.
- **Open.** Whether the rule survives the Higgs's lending of `T`. A photon meeting an elementary fermion is mirrored
  (§3a); absorption by matter waits on optical phonons (particle-probes.md 22).

## 5. Spin and size

- **Spin is the circulation of the halves** (hypothesis, after Hestenes). In the Dirac theory, a particle's
  instantaneous velocity is always ±c, jittering at `2mc²/ℏ` (zitterbewegung, established). Read as light-speed
  circulation on a radius `ℏ/2mc`, it has angular momentum exactly `ℏ/2`. Per Compton wavelength of light travel,
  the circulation turns `4π` and the spinor's half-angle turns `2π`: one cycle of de Broglie's clock. The 720° of
  spin ½ is the clock's tick.
- **The clock turns about the spin** (proved 2026-12-18). The self-interaction of §3c, the vector phase `(u, ū)` on
  the halves `H = [ψ χ]`, and the spin `S = ψψ† − χχ†` of §2 are one thing:
  `2·H·diag(u, ū)·H† = (u + ū)·P + (u − ū)·S` (`clock_spin`). Acting on the halves from the right, the clock is the
  turn `R = ((u + ū)·P + (u − ū)·S)·adj P` acting from the left, scaled by `2 det P` (`clock_turn`). `R` keeps each
  half's direction, turning `ψ` by `u` and `χ` by `ū` (`clock_eigen`), so it turns the plane between the two null
  halves: at rest, `R = m((u + ū)·m + (u − ū)·S)`, a rotation about the spin axis by twice the angle of `u`. `S` is
  the axis and the clock is the turning, which is Hestenes's reading of the Dirac spinor's phase as a rotation in the
  spin plane (established). The label cannot see it, as §3c found, and that is what lets the clock tell two
  particles with one label apart.
- **Opposite spins are opposite clocks** (proved). Swapping the halves keeps `P`, reverses `S`, and the clock `u` of
  `(χ, ψ)` is the clock `ū` of `(ψ, χ)` (`clock_opposite`). Which way a clock turns about its axis is a sign, so
  "opposite" is discrete, not a matter of labels being exactly negatives.
- **A particle's size is the reach of its field**, not a path it traces. An elementary particle sits on a lattice
  site. Its field is a pattern whose wavelength is how far light gets in one of its internal cycles. A slowly turning
  particle has a large field and a small mass. Larger objects are composites, held together by the alignment of
  their parts' fields.
- **Small turns are exact.** A lattice element `w` set against its conjugate gives the pair `(w, w̄)`, a rotation by
  `2·arg w` that is exact at any angle the ring allows. These angles are dense, so a particle can turn by a tiny angle
  every tick and stay exact.
- **What the lattice step is not fixed by.** A field's reach can be any number of steps, so the Compton wavelength
  does not calibrate the step. Mass ratios become ratios of turning rates, and the rule has to produce them.

## 6. Earlier draft (1+1, positions as tessarines)

The first draft took positions to be tessarines, with the field at a particle `Σ c_q · (x − x_q)⁻¹` and velocity
turned by a Cayley transform. Its algebra is proved and still stands (`Particles.lean`, first part): the inverse
fails only on zero divisors, which on the real slice is the 1+1 light cone, and the Cayley transform keeps the
velocity's norm exactly when its argument is pure. It was replaced because the 1+1 slice of ℤ[ζ₁₂] has no null
points (light could not move on it), and because velocity is a projective point, not a unit.

Two numerical results from it carry over (`HistoryTest` in vexelray-sim-quantum, floating point, 1+1):

- **A ticking particle makes two null waves.** The kernel summed over a particle's ticks is a cotangent in each
  light-cone coordinate, with the Doppler-shifted period of the tick. The dispersion is `ω² − k² = (4π/Δτ)²`: the de
  Broglie form, the tick playing the Compton period (checked numerically; that it is the matter wave is a
  hypothesis).
- **Time-symmetric histories exist where weak.** Two particles each solved in the other's whole field, past and
  future: for coupling × duration below about 10⁻³, iteration finds a history and the same one from different first
  guesses. Above it, iteration fails, which says the near-null terms make the problem hard, not that no history
  exists.

## 7. Open

The working list of what to probe next, with what each needs and when it is done, is
[particle-probes.md](particle-probes.md).

- **The position lattice in 3+1.** Positions are Hermitian matrices too. Over ℤ[ζ₁₂] spinors, a photon's step has a
  real diagonal (in ℤ[√3]) and a complex off-diagonal (in ℤ[ζ₁₂]). The lattice should be the one those steps generate;
  which it is, and whether it is discrete in the sense `Window12.lean` proves, is open. `Particles.lean` works over the
  Gaussian integers, where photon steps are integer Pythagorean quadruples, and does not yet reach ℤ[ζ₁₂].
- **The field itself.** Derived in §3b for uniformly moving sources. Open there: the square root, the radiation
  field, and which charge couples.
- **Full color.** `ζ^q` gives triality, the center of SU(3). Which of three colors a quark has, and gluons mixing them,
  needs a three-component state that nothing here has. Color also cannot share spatial rotation's unit, or rotating a
  proton would change its quarks' colors; the ways out are a separate product channel or `ζ₃` in the tessarines'
  `k`-circle ([hypothesis.md](hypothesis.md), Section 11).
- **Isotropy.** Photon directions from lattice spinors are dense on the sphere, so straight light is exact in many
  directions. Whether that is enough for the bound of about 10⁻¹⁷ on direction-dependent light speed is to check.
- **Why the values are ±1.** The bit is the lattice charge `T` (§4), but its values come from the matter content.
  The weak interaction that flips its sign, and why only left halves are doublets, are not in the sketch.
- **Two per orbital.** A site holds one fermion (§4), so an orbital is a pattern of sites, and two electrons of
  opposite spin sharing one has to come from the dynamics, plausibly their clocks (§5).
- **How matter absorbs light.** Meetings are mirrors and keep every elementary mass (§3a), so a photon is never removed
  by a two-body meeting. Absorption is a property of patterns, and it waits on optical phonons (§3e, particle-probes.md
  22). Spectral lines and the photoelectric effect come after.
- **Self-interaction effects from pairs alone.** A charge has no field of its own (§3e). For `g − 2` the pairs-only
  route is the Gerasimov–Drell–Hearn sum rule: meetings must see spin and have inelastic outcomes, integrating to
  about 289 μb for the electron (§3a, particle-probes.md 25). The elastic part must integrate to zero, so the
  anomaly needs an emission rule and a photon helicity (particle-probes.md 26). The Lamb shift and spontaneous
  emission are not checked.
- **Where `E = ħω` fails.** Forced by the two conservation laws (§3h), it must break near the lattice scale, where
  phase gradients wrap; how a pattern of rays keeps its phase moving at the speed of light is assumed.
- **How the shared part moves.** The cross term holds the pair energy (`cross_det`); how it rides on the lattice
  is not said.
- **Photon heights in practice.** That lamp light's heights are large enough is argued from its history, not
  computed (§3f); positions between lattice points need occupancy restated (particle-probes.md 10).
- **Mass ratios.** The rule must produce them; any species given its own rate by hand is unforced bits.
