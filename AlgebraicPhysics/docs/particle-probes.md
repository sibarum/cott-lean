# Particle sketch: what to probe next

A working list for the [particle sketch](particles.md). Each entry says what to establish, why it matters, how to
check it, and what kind of work it is: **proof** (Lean, exact), **model** (a decision to make before anything can be
proved), or **numeric** (a run). Take an entry, mark it *in progress* with your session or name, and update it when
done. Started 2026-12-18.

**Reframed 2026-12-18.** The sketch is now read as [units and readings](units-and-readings.md): the step is built
from units, and the rules for motion and meetings are targets, not rules. Its questions 0–4 come before the model
entries below that refine those rules (21–27). The targets those entries collected stay; their meeting and emission
rules are set aside.

The structure so far, in one line: a particle's label is the sum of two null spinor halves (energy-momentum), their
coupling is the mass, the field turns both halves by an exact Cayley pair, a source's field is the traceless part of
`R · adj P`, and the type is a point of the anomaly lattice, `(3(B − L), T)`. Proofs are in `Particles.lean`.

**Read first.** "Rational" in this project means an unquotiented pair, never ℚ. Nothing physical is imposed: a rule
added by hand counts as unforced bits. Values from quantum mechanics are read as quotients (one half's reading) of a
state that holds both halves.

## Ready to prove

These need no further decisions.

1. **Spin is the difference of the halves.** *Proof. Done 2026-12-18: `spin_orthogonal`, `spin_length`,
   `spin_transform`, `mink_transform`, `field_keeps_spin_angle` in `Particles.lean`; particles.md §2 and §3a.*
   With `P = ψψ† + χχ†`, take `S = ψψ† − χχ†`. Since both halves are null, `S·P = 0` and `S·S = −P·P`: spin is
   orthogonal to momentum, spacelike, with length the mass. The field step acts on `ψ` and `χ` alike, so `P` and `S`
   transform by the same `A·(·)·A†`; in a pure rotation (a magnetic field), helicity is kept. That is the `g = 2`
   signature that particles.md §3a marks "derived, to be checked". Minkowski product of Hermitian matrices:
   `⟨A, B⟩ = (tr A · tr B − tr (A·B))/2`, or `det (A + B) − det A − det B` doubled; pick one and prove the polarization.
   Done when: `spin_orthogonal`, `spin_length`, `spin_transform`, and helicity kept under a rotation step, in
   `Particles.lean`; particles.md §2 and §3a updated (sum = momentum, difference = spin, coupling = mass).

2. **The mass of two photons.** *Proof. Done 2026-12-18: `two_photon_mass`, `two_photon_mass_range`,
   `back_to_back` in `Particles.lean`; particles.md §2.*
   `det (ψψ† + χχ†) = |ψ ∧ χ|²` should equal `2E₁E₂(1 − cos θ)` in the photons' energies and angle: largest back to
   back, zero when parallel. The exact form, in the doubled integer coordinates of `lightRay`: four times the
   determinant equals `T₁T₂ − X₁X₂ − Y₁Y₂ − Z₁Z₂` doubled, the Minkowski product of the two light rays.
   Done when: proved over Gaussian integers, and stated in particles.md §2.

3. **Charge conservation through the mass coupling.** *Proof, table check. Done 2026-12-18: `mass_keeps_charge` in
   `Particles.lean`; particles.md §4.*
   On each Dirac fermion, right half `T` plus the Higgs's `T` (`H` for down-type, its conjugate for up-type) equals
   the left half's `T`; the same for `6Y` and `3(B − L)`; and `Q` is the same on both halves (already in
   `charge_from_type`). The first draft of this entry had left and right swapped.
   Done when: a `decide` check over `diracFermions` in `Particles.lean`.

4. **Port the label proofs to ℤ[ζ₁₂].** *Proof. Done 2026-12-18: the general section of `Particles.lean`
   (`nullR`, `mass_eq_couplingR`, `massless_iffR`, `nullR_mulVec`, `momentumR_transform`, `phase_invisibleR`, over
   any commutative star ring) and its `ℤ[ζ₁₂]` instances (`phase_invisible12`, `mass_eq_coupling12`,
   `momentum_transform12`, `null_gauss`); `Z12` is now a `StarRing` in `Lattice12.lean`; particles.md §4. The spinor
   is `Fin 2 → Z12`, two Weyl components each `a + b·ω`, not `Lattice12`'s Dirac `ES`. `massless_iff12` followed
   once `Lattice12.lean` proved `Z12` an integral domain (`gnorm_eq_zero`, by descent on `x² + y² = 3(z² + w²)`).*
   `Particles.lean` works over Gaussian integers, so `phase_invisible` covers the four Gaussian phases, not the twelve.
   Redo `null`, `mass_eq_coupling`, `phase_invisible` for spinors over ℤ[ζ₁₂] (see `Lattice12.lean` for spinors as
   pairs `ψ₀ + ψ₁·ω`, and `Charge12.lean` for the ring). Generalising the lemmas to any commutative star ring may do
   most of it at once.
   Done when: `phase_invisible` holds for every `ζ^q`.

5. **Wire `Particles.lean` into the library.** *Housekeeping. Done 2026-12-18 (commit 23a96d8).*
   It is not imported in `AlgebraicPhysics.lean` and has no row in the README's file table, so the library build and
   the axiom check do not cover it. Check with the user first: `AlgebraicPhysics.lean` may have their uncommitted
   edits.

## Needs a model decision first

6. **The ternary site rule, tested against hydrogen.** *Model, then proof. Done 2026-12-18: the rule fails;
   `Occupancy.lean`, particles.md §4. On `(T_L, T_R)` alone an electron annihilates with an up quark or a neutrino. On
   the full type (color slots of 11 plus the pair) the elementary meetings are right, `e⁺e⁻` included, but combining
   builds the proton on one site and hydrogen is zero in every component, so it annihilates. Any rule that sums
   charges on one site does: `B` and `L` apart are not in the anomaly-free lattice. What survives: one fermion per
   site, annihilating when the types sum to zero (exactly particle with antiparticle) and reflecting otherwise.
   Hydrogen is stable, and partial annihilation (`π⁻ p → n γ`) emerges with nothing decided per case. Open: two per
   orbital, which must come from the dynamics.*
   particles.md §4 proposes a type pair `(T_L, T_R)` per site with balanced ternary components, empty as `(0, 0)`, and
   combine-or-reflect decided by whether sums stay in range. Write the rule down exactly, then check the first case
   that could kill it: a proton (u, u, d) and an electron meeting must not annihilate, because hydrogen is stable.
   Also check `e⁺e⁻` does annihilate. This is the most informative test of the occupancy idea.

7. **The square root in the field.** *Model. Decided 2026-12-18: avoid the root. Proved: `cone_quadratic`,
   `cone_discriminant`, `null_root_free` in `Particles.lean`; particles.md §3b.*
   The 3+1 Coulomb field `F = q · det P · T / (−det T)^(3/2)` (§3b) has one `√` per source. The root is the
   retardation: `−det T` is the discriminant of the light-cone crossing `det (R + λP) = 0`. On the light cone,
   `det R = 0`, it is the square `(tr (R · adj P))²` and the field is rational. Left open, and moved to 9 and 10:
   which lattice events are null-separated, so that the field acts along light rays, and how a time-symmetric sum
   over retarded and advanced points is made from them.

8. **Signs and conventions in the field's action.** *Proof. Done 2026-12-18: `fieldOf`, `lorentz_force`,
   `moving_source`, `electric_push`, `magnetic_turn`, `parallel_currents` in `Particles.lean`; particles.md §3b.
   Convention: `R` runs from the source to the particle; `T`'s Hermitian part is electric, its anti-Hermitian part
   magnetic, `B = v_s × E`. Two factors were wrong and are fixed: `F` needs a 4 because `T` is doubled, and `X` has
   `4E_p`, not `2E_p`, because the Cayley step is `1 + 2X` to first order. The exact magnetic sense holds while the
   tick is less than a quarter turn of its generator (`a < n`).*
   §3a–§3b give `X = (q_p Δt / 2E_p) · Σ F` from the spinor Lorentz force. The sign, and which part of `T` is electric
   and which magnetic, are unchecked. Check that like charges repel and that a charge circles in a magnetic field in
   the right sense, from the Cayley step.

9. **Radiation as photons.** *Model.*
   §3b's field is the Liénard–Wiechert velocity field only. Hypothesis: radiation is real photons, emitted when a label
   changes, not part of the computed field. State when a particle emits (on contact events only, or whenever its
   label is turned), and check energy-momentum is conserved by labels alone.

10. **The position lattice in 3+1.** *Model, then proof.*
    Positions are Hermitian matrices. A photon's step over ℤ[ζ₁₂] spinors has a real diagonal (in ℤ[√3]) and a
    complex off-diagonal (in ℤ[ζ₁₂]). Find the lattice these steps generate, and whether it is discrete in the sense
    `Window12.lean` proves. Time is ticks, not a lattice coordinate.

11. **Full color: three slots.** *Model. Partly done 2026-12-18: `Occupancy.lean` uses the slots, and they give the
    table's charges with `6Q = 3(B − L) − 3T_R` (`charges`); on hydrogen they do not help, since the proton fills
    the three slots with `+1` and the electron with `−1` (entry 6).*
    A hypothesis from the conversation, not yet in particles.md: give each site three color slots, each ternary, with
    `3(B − L)` their sum. A quark fills one slot (which is its color); a lepton fills all three equally, which makes it
    colorless; triality is the sum mod 3. It echoes Pati–Salam's "lepton as fourth color". Check it reproduces the
    table's charges and see what it says about hydrogen (entry 6).

19. **What sets a photon's direction height.** *Model. Done 2026-12-18: nothing has to; it comes from the history.
    particles.md §3f; `null_scale`, `mirror_raises_height` in `Particles.lean`. Energy is not the spinor's size: in
    lattice momentum units a visible photon would need `a ≳ 100 nm`. Labels are pairs over their scale, so energy and
    height are independent, and every exact step multiplies sizes: an axis photon mirrored off an electron `(5, 3, 0,
    0)` leaves at height 17. Lamp light, after countless meetings, has astronomically large heights and passes the
    lamp test (argued, not proved). Heights can come back down (the mirror is reversible). Redshift would act on the
    scale. The CMB gets large heights too, which weakens entry 20. The static-field spec from entry 23 moved to 24.*
    Added 2026-12-18.
    Context when the entry was added: the field is carried by real photons, not computed,
    which keeps it local (an automaton rule) and root-free (entry 7: every emission–absorption pair is null). A photon
    with spinor `ψ` moves at exactly 1 lattice unit per tick along `(X, Y, Z)/T`, `T² = X² + Y² + Z²`, and lands on a
    lattice point every `T` ticks (`T` after dividing out common factors). Landing every tick allows only the six axis
    directions, over ℤ and over ℤ[√3] alike, so `T` must vary. Its directions are rational points on the sphere, which
    leave holes of angular radius about `1/(T₀ · N)` around each direction of height `T₀`, for heights up to `N`.
    The height is fixed at emission and kept in free flight. What fixes it is open: the spinor's size, which is the
    photon's energy (`tr ψψ†`), or a primitive direction times a multiplicity that carries the energy separately (a
    Gaussian scalar scales the label by `|a|²` and keeps the direction). Also open: whether redshift acts on the
    direction's height or only on the multiplicity.
    Done when: a rule is chosen that passes the lamp test (a point source of ordinary light shows no pattern of
    discrete rays at any distance we can measure) and says whether any light, the CMB in particular (entry 20), can
    have coarse directions.

21. **Can a free electron absorb a photon?** *Model, then proof. Done 2026-12-18: no, it is mirrored;
    `absorb_raises_mass`, `mirror`, `mirror_sum`, `mirror_det`, `mirror_null`, `mirror_rest`, `mirror_twice`,
    `compton_backscatter` in `Particles.lean`; particles.md §3 and §3a. Absorption always raises the mass. The
    meeting's outcome is the mirror through the total `Q`, `X ↦ Q·adj X·Q / det Q`: conserving, mass-keeping,
    reversible, parity in the centre-of-momentum frame, and Compton's formula at 180°. If the outcome depends on the
    labels alone it is forced (pass-through being forbidden). Open: atoms do absorb light, and
    two-body mirrors cannot; that is a property of patterns and waits on optical phonons (entry 22).
    Also open: the Klein–Nishina spread of angles (from spin, the clock, or photons as interfering
    patterns), what the mirror does to spin, and annihilation's split into two photons. A quiet
    assumption found later: the mirror is blind to charge, but neutrinos do not scatter light, so whether a photon and
    a fermion meet must depend on charge (particles.md §3a). And `g − 2` says meetings must see spin
    and have inelastic outcomes (entry 25).*
    §3 says absorbing adds `φφ†` to the label and raises the mass. A free electron cannot absorb a real photon:
    energy and momentum cannot both be conserved at fixed mass; it Compton-scatters instead (established). One
    fermion per site (entry 6) makes every meeting two-body. Either an elementary fermion's mass changes, and
    electrons would come in a spread of masses, or something in the meeting rule keeps it.
    Done when: the meeting of an elementary fermion and a photon has a rule that adds no choice, its consequences are
    checked against Compton scattering, and what it says about absorption by atoms is stated.

22. **Optical phonons: how a pattern takes up light.** *Model. Partly done 2026-12-18: particles.md §3e;
    `collinear_no_magnetic`, `neutral_no_net_push`, `composite_heavier` in `Particles.lean`. The antiphase mode needs
    no new rule: opposite charges attract, meet, are mirrored, and bounce with the centre fixed, and a uniform field
    drives only the relative motion. Two charges give a bounce, not a harmonic mode; that needs several charges and a
    run (10, 13). Found on the way: a pattern of labels is never lighter than its parts, so negative binding needs a
    charge's mass to include its field, with the fields of opposite charges interfering destructively; and the
    computed field keeps no energy ledger, so patterns need the photon-carried field of entry 19.* Added 2026-12-18.
    Absorption by matter waits on this (entry 21; the user's call). An optical phonon is a vibration in which
    neighbouring opposite charges of a pattern move against each other; it carries a dipole, so light drives it, and
    an ionic crystal reflects or absorbs strongly near its frequency (the reststrahlen band, phonon-polaritons;
    established). In the sketch every elementary fermion keeps its mass in every channel (field step, mirror), so a
    pattern can take up energy only as motion of its parts, which raises its own mass (`absorb_raises_mass` holds
    for a composite). Questions, none decided: what a pattern of opposite charges is on the lattice and what holds it
    (the field of §3b, or photons carrying it, entry 19); whether its antiphase mode comes out of the field step
    alone; how a photon drives it, through the field it carries or through mirrors off the charges; where the photon's
    label ends up; and whether the mode's energy is discrete, which would be where quanta come from.
    Done when: a two-charge pattern's antiphase mode is derived from the existing rules, and how light couples to it
    is stated, before spectral lines or the photoelectric effect are attempted.

23. **A particle's mass includes its field.** *Model, then proof. Resolved 2026-12-18 by entry 24: the title's premise
    was the error. A charge has no field of its own, so there is no self energy to bound; the field energy is shared
    between pairs. Earlier work: particles.md §3e;
    `bare_mass_nonneg`, `field_within_mass` in `Particles.lean`.* Added 2026-12-18.
    Forced, given the photon-carried field (19): labels conserve energy-momentum, the field must hold energy, and a
    charge never comes without its field, so its measured mass is coupling plus field. Bound patterns are then lighter
    than their parts through the fields' destructive interference, as hydrogen's 13.6 eV requires (the deuteron's
    2.2 MeV asks the same of the strong field). The algebra has no negative bare mass (`c·c̄ ≥ 0`), so a charge's
    field never outweighs it. The test
    this sets: a Coulomb field outside radius `a` holds `αħc/2a`, equal to the electron's whole mass at about 1.4 fm,
    and the electron is pointlike to about `10⁻¹⁸ m` (established). So inside a femtometre the field's energy must
    stop growing like `1/a`, as quantum electrodynamics' log does (Weisskopf, established).
    Done when: the sketch says what shapes the field near a charge so that its energy stays within the charge's mass,
    or this is shown impossible.
    Worked 2026-12-18 (particles.md §3e; `field_from_coupling`, `null_source_no_field`): the field is the coupling's,
    and a half alone has none, but the halves as a cutoff at the Compton wavelength are refuted by Møller and Bhabha
    scattering, which see Coulomb far inside it. What is left is a spec, now entry 24: the static field's force is
    Coulomb's to `10⁻¹⁸ m`, its energy stays under the mass, so near a charge it is sub-quadratic in its strength,
    while radiation's energy is `E²`. A steady in-and-out stream of field photons meets the first two, but its energy
    grows with the stream's reach, which would make masses depend on surroundings.

24. **What carries the static field.** *Model, then proof. Done 2026-12-18: pairs share it; no charge has a field
    of its own. particles.md §3e; `cross_det`, `cross_opposite` in `Particles.lean`. §3b's field step already
    computes the field from the other sources only, the form of Wheeler–Feynman direct interaction. The pair energy
    is the cross term of their spinors, never a particle (`det = −c·c̄`), and it can be negative, so it holds the
    energy a falling pair gains. All four requirements are met, and entry 23's 1.4 fm trouble came from a self term
    the sketch never had. The risk: QED's self-interaction effects (Lamb shift, `g − 2`, spontaneous emission) must
    come from the other charges, as direct-action electrodynamics claims (Hoyle–Narlikar, Davies; not checked).*
    Added 2026-12-18, split from entries 19 and 23.
    Whatever carries the static field must give Coulomb's force down to `10⁻¹⁸ m` while its energy near a charge
    stays under the charge's mass, so sub-quadratic in its strength there; radiation's energy must still go as `E²`;
    and a charge's mass must not depend on its surroundings. Entry 19 settled what sets a photon's direction height
    (its history), which says nothing here: field photons are labels like any photon, and their energy is their scale.
    The one candidate so far, a steady in-and-out stream of field photons, meets the first two and fails the last.
    Done when: a carrier is found that meets all four, or the four are shown incompatible on the lattice.

25. **g − 2 from meetings.** *Model, then numeric. Worked 2026-12-18 (particles.md §3a), waits on 26: the target is
    `3α/16π` of the Thomson cross section, so the elastic meeting must integrate to zero however it sees spin (else
    `a ≈ 0.06`), and the anomaly sits in inelastic meetings, a photon emitted or a pair made, one power of `α` down.
    A free charge cannot emit (`no_free_emission`). Emission and helicity are now stated (26), and `E = ħω`
    is derived (27): the inelastic integral can now be set up.*
    Added 2026-12-18.
    The sketch gives `a = 0` exactly: the field step turns spin with momentum (`field_keeps_spin_angle`, `g = 2`), and
    the mirror is blind to spin. Measured `a_e = 1.15965218 × 10⁻³`, universal (positron equal, muon's leading part
    the same), so not from surroundings. With no self field (entry 24), the pairs-only route is the
    Gerasimov–Drell–Hearn sum rule: `2π²α a²/m² = ∫ (σ₃/₂ − σ₁/₂) dν/ν`, about 289 μb for the electron. Spin-blind
    two-body meetings give zero, as tree-level quantum electrodynamics does at `g = 2`. So meetings must see the spin
    `S` and have inelastic outcomes (a photon emitted, a pair made), which is also what Klein–Nishina's spread of
    angles asks (entry 21). Assumed, not shown: that the sketch's cross sections, as distributions over phases, obey
    the sum rule.
    Done when: a meeting rule that sees spin is stated, and its helicity-weighted integral is computed against
    289 μb, or shown to be zero for every such rule.

26. **When a charge emits.** *Model, then proof. Done in part 2026-12-18 (particles.md §3g; `kick_transverse`,
    `kicks_telescope`, `field_square`): every kick emits `q·(P'/(P'·K) − P/(P·K))` in each light direction, and
    the amplitudes interfere. It is transverse because charge is kept, gives Low's spectrum for one kick, and for a
    field step's small kicks it is the classical radiation integral, Larmor's power (that the lattice sum reaches it
    is not shown). Helicity is the sense in which the radiation field's spinor turns: a null field is one spinor
    squared. Open: quanta, entry 27.* Added 2026-12-18, from entries 25, 22 and 24.
    A free charge cannot emit (`no_free_emission`), so emission happens in a meeting or a field. Three things wait on
    it: the inelastic meetings that must carry `g − 2` (25), the photons a forming pattern radiates (hydrogen's
    13.6 eV, particles.md §3e), and radiation reaction, which with no self field (24) is the recoil from emitted
    photons. Low's theorem (established) fixes soft emission from the charge and the elastic kick alone, so the rule
    should follow from the mirror and the field step's `q`, with nothing added. Alongside it: what a photon's helicity
    is (one candidate, the sense in which its phase turns).
    Done when: emission is a rule that gives Low's soft spectrum for a mirror kick and Larmor's power for a charge in a
    field, with the photon's helicity defined.

27. **A photon's energy and its frequency.** *Model, then proof. Done 2026-12-18: forced, not added. particles.md
    §3h; `null_mink`, `one_ratio` in `Particles.lean`. Labels are kept by rule and phase gradients by translation
    invariance; each particle's two are parallel (a photon's phase gradient is null and orthogonal to its ray, and
    two light rays are orthogonal only when parallel); a meeting that turns a photon then forces one ratio, `1/ħ`.
    A fermion at rest turns its common phase at `mc²/ħ`. It must fail near the lattice scale, where phase gradients
    wrap: an energy-dependent speed of light, bounded by gamma-ray bursts. Assumed: a photon's phase pattern moves at
    the speed of light; neutrinos are tied only once weak meetings exist.* Added 2026-12-18, from entry 26.
    The emission rule gives a classical amplitude. Counting it as photons needs `E = ħω`: a photon's energy tied to how
    fast its phase turns. In the sketch a photon's energy is its label over its scale (entry 19) and its phase rate is
    not defined. A fermion's clock turns about its spin (particles.md §5), which may be where a rate comes from.
    Waiting on it: the soft-photon count, the frequencies a pattern radiates (spectral lines, entry 22), and the
    inelastic integral for `g − 2` (entry 25).
    Done when: a photon's phase rate is defined from the rules and shown proportional to its energy, or shown not to be.

## Numeric

12. **A solver for strong-coupling histories.** *Numeric.*
    `HistoryTest` (vexelray-sim-quantum) finds time-symmetric two-particle histories by iteration only while coupling ×
    duration is below about 10⁻³. Try Newton on the whole history, or continuation in the coupling. If several
    histories exist, that is where "which one is realised" becomes concrete.

13. **An exact run on the lattice.** *Numeric, after 7 and 10.*
    Replace the floating-point 1+1 run with an exact 3+1 run: lattice positions, labels as spinor pairs over ℤ[ζ₁₂],
    the Cayley field step, contact events. Start with two particles.

14. **Hand a run to the audit.** *Numeric, after 13.*
    A detector made of particles; map arrivals to readings and give them to vexelray-sim-quantum's `Audit` and
    `Observed`, with the joint χ² and lag checks of `LiftTest`. This is where the sketch meets the deterministic
    quantum experiment.

15. **Isotropy.** *Numeric or proof.*
    Photon directions from lattice spinors are dense on the sphere. Check how close straight light gets to an arbitrary
    direction within a given spinor size, against the bound of about 10⁻¹⁷ on direction-dependent light speed.

20. **The direction holes as a sky map, against the CMB.** *Numeric, after 19 and 10. Weakened 2026-12-18: on
    entry 19's answer the CMB, last scattered after many scatterings, has large heights like any light (particles.md
    §3f), so this needs the early universe's heights to have stayed small.* Added 2026-12-18.
    Hypothesis (the user's): the CMB is the only light still visibly aligned with the lattice, since it is the only
    light that has streamed freely since one emission epoch and arrives from the whole sky alike, so a pattern in which
    directions are available can show only there. Map the holes of entry 19 on the sphere for directions up to height
    `T`, for the cubic lattice and for the ℤ[ζ₁₂] view (12-fold, not cubic), and expand the map in spherical harmonics.
    Cubic holes put power in `ℓ = 4, 6, …` aligned to one frame. Compare with the CMB's large-angle anomalies (the Cold
    Spot, the quadrupole–octupole alignment, the hemispherical asymmetry; established, significance debated) and with
    Planck's null result for matched circles from a symmetric topology (established). Also check the same rule at
    short range, where holes are largest: near a source the field would be anisotropic around the axes.
    Done when: the hole map's low multipoles are computed for both lattices, as a function of `T`, and set beside the
    CMB's, with the `T` a degree-sized hole needs.

## Longer range

16. **Mass ratios.** Masses are turning rates (§5) or couplings of halves (§2). The rule has to produce ratios such
    as 206.77 (muon/electron) and 1836.15 (proton/electron); a species given its own rate by hand is unforced bits.
17. **Why ±1.** `T`'s values come from the matter content (one generation, `ν_R`), which is input. Why left halves are
    doublets is not in the sketch.
18. **Anomaly cancellation from the lattice.** Open in [charges.md](charges.md): the index is exact for abelian
    backgrounds only.
