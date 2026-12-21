# Clifford machines: distinction, rotors and Bell correlations

Dec 20, 2026 · @James

## Summary

Bell correlations come from geometry, not from spooky influence or hidden instructions. An entangled photon pair is one Clifford rotor, a relation rather than two objects, and the measured correlation is that rotor’s scalar part squared. Nothing travels backward in time and nothing is decided in advance; the correlation is the symmetric part of the geometric product between the two detector settings.

The chain in six steps:

1. A distinction is a vector. It has no properties of its own, only relations.
2. A relation between two distinctions is their geometric product: ba = b·a + b∧a.
3. A photon is a rotor: a relation, not a thing with an absolute orientation.
4. An entangled pair is one rotor. Emission and both detections are joined by null paths, so from the photon’s side they are not separated.
5. The pair’s state is fixed at emission. Each measurement reads that relation against its own setting. Only relative sign exists, so each list alone is random.
6. The probability of matching results is the rotor’s scalar part squared, which gives the cosine correlation and a CHSH score of 2.83.

## The mythos: the universe as the formation of distinction

The universe begins as the sudden formation of distinction. Two regions form. Each has a position relative to the other, but neither can tell itself apart, because they are symmetric. The regions then mix and branch into further distinct regions.

This is the mythos of Clifford machines. Clifford algebra has the same shape:

- A single distinction is a generator e with e·e = +1, -1 or 0.
- Two symmetric regions are e1 and e2. Their only intrinsic difference is orientation: e1e2 = -e2e1. Swap them and the orientation flips.
- A distinction that squares to 0 is null: real, but invisible to itself. That is the first two regions, which exist relative to each other but cannot tell themselves apart.
- Mixing two distinctions creates something neither had alone: e1e2 squares to -1, a rotation.
- Branching doubles: n distinctions give 2^n regions (scalars, vectors, bivectors and so on).

The mythos is not decoration. It is the intuition that picks out which mathematics to use, and it points directly at the relational reading of quantum correlations below.

## Why distinctions are directional

Distinctions must be directional because they have no absolute value. The electric potential is the physical model: shifting it everywhere by a constant changes nothing, so only differences in potential are physical. A difference has a direction, and the field built from those differences is a vector, E = -∇V. Having no absolute value does not remove information; it turns it into direction.

The same holds for distinctions. With no absolute value, a distinction can only be a difference, so it is a vector. The product of two differences is a rotor, the relation between them. In spacetime algebra the electric and magnetic fields together form one bivector, F, the same grade-2 structure a product of two directions produces. Electromagnetism, built from potential differences, lands in the same structure as the rotors of the mythos.

## Relations as geometric products

Every relation between two distinctions u and v is their geometric product, uv = u·v + u∧v, and the two parts mean different things:

- u·v, the symmetric part, measures agreement: how much one lies along the other.
- u∧v, the antisymmetric part, measures difference: the oriented plane the two span.

For unit vectors, uv = cos θ + B sin θ, where B is the unit plane. Every relation is an angle. Aligned distinctions commute and give pure agreement. Perpendicular ones anticommute and give pure difference.

Relations also act. Sandwiching one distinction with another, n v n, reflects v across n. Two reflections make a rotation by twice the angle between them. A rotor is the product of two vectors, so a rotor is a relation that has become an action.

## Photons as rotors, pairs as one relation

A photon is a rotor: a relation between distinctions, not an object carrying a direction. Its polarization state is a spinor on the Poincaré sphere, where polarizers 90° apart are opposite points. A polarizer at angle θ therefore corresponds to a rotor with half-angle θ, which is why photon correlations run as cos 2θ. The doubling comes from projecting the spinor onto the unit circle: written as a unit complex number z = e^(iθ), the projection is the squaring map z → z² = e^(2iθ). It is the same squaring that gives the Born rule, so angle doubling and the square in the probability are one operation.

Entangled photons are already correlated, but what they share is a relation, not a value. A shared polarization line cannot be the explanation: two photons with the same random line, each passing its polarizer by Malus’s law, agree only 75% of the time when both polarizers are set to the same angle. Entangled photons agree 100% of the time at every common angle. No single line matches along every axis; a relation does.

The interval between a photon’s emission and its absorption is null, so no proper time passes along its path. For an entangled pair, Alice’s detection connects back to the source by one null segment, and the source connects to Bob’s detection by another. The pair is one relation viewed from both ends, and the state of the photon never changes between emission and detection, because from the photon’s side those are not separate moments.

## The middle drops out

The two detections do not need to be at zero interval from each other. The photon’s internal state is set at
emission regardless, and the comparison of the two records does the rest.

Let a be Alice’s detector axis, b Bob’s, and p the photon emitted from the source. Alice sees ap; Bob sees pb. When the
records are compared, the photon meets itself, p p = 1, and the middle drops out:

(ap)(pb) = a(pp)b = ab

So the information of both detectors is not available until both results are compared, and what is then available
depends on the settings alone:

- **Each list alone is random.** Alice’s record ap depends on p, which she does not know; so does Bob’s.
- **The comparison is fixed.** p cancels, leaving ab, whose scalar part is a·b. The correlation is a function of the
  two settings and nothing else.
- **The state never needs the settings.** p is set once, at emission; a and b only decide how it is read.

**Only relative sign exists.** p and −p are the same emission: replacing one by the other flips the sign of both
records, ap and pb, and leaves their product ab unchanged. A single side’s sign is therefore a convention, a gauge, and
only the comparison is invariant. This is why the third Bell assumption, a result held by each detector alone, is the
one dropped: such a result is not invariant, and the joint fact is.

Bob’s natural record would be bp; pb is its reverse. The comparison reads one end of the relation backwards, which is
what one relation viewed from both ends means.

## Where the correlation comes from

The probability that two detectors give the same result is the scalar part of the rotor between their settings, squared. For spin-1/2 with settings at angle θ, the rotor R = (1 + ba) / |1 + ba| has scalar part cos(θ/2), so P(same) = cos²(θ/2) = (1 + cos θ)/2 and the correlation is cos θ. For photons the same rule gives cos²Δ for polarizers Δ apart, which is exactly Malus’s law.

The squared scalar part has several geometric meanings, all the same quantity:

- Pythagorean split: for a unit rotor, scalar part squared + bivector part squared = 1. P(same) is the share carried by agreement (the symmetric part); P(different) is the share carried by difference (the antisymmetric part).
- Shadow: the squared length of one unit direction’s projection onto another. This is Malus’s law, cos²Δ.
- Thales’ triangle: a setting and its opposite point form a diameter; the other setting on the circle makes a right triangle whose squared legs, divided by the squared diameter, are P(same) and P(different).
- Half-angle average: cos²(θ/2) is the midpoint between certainty (1) and the full-angle agreement (cos θ).
- Archimedes’ cap: (1 + cos θ)/2 is the fraction of a sphere’s surface inside a cap, because cap area depends linearly on height.

Malus’s law is the right physics; what matters is what it acts on. If each photon carried its own polarization line from the source, the correlation would be half strength, ½ cos 2Δ. The emitted state is not a line but a relation, “same along any axis”, fixed at emission and independent of the settings. Each detector reads that relation against its own setting, and comparing the two readings gives the full cos²Δ.

A polarizing lens is the everyday version of the same mechanism. A single photon passes a polarizer with probability cos²θ, where θ is the angle between its polarization and the polarizer’s axis: the squared scalar part of the rotor between the two directions. A beam is many photons, so the fraction of light that gets through is that same probability. In an entangled pair the rule is unchanged; each photon is read against the other half of the relation instead of its own polarization. One rule covers a polarizing lens, a Bell test and a qubit measurement.

### Why the square: a two-sided meeting

The leading candidate for why probability is squared is that a measurement is a meeting from both sides. The sensor does only half the work; the photon meets it the rest of the way.

Rotors already work this way. A rotor rotates a vector by sandwiching it, v → R v R̃, and each side contributes half the angle, which is why R = exp(Bθ/2) carries θ/2. If the sensor supplies one half and the photon the other, each contributes the scalar part cos(θ/2), and the meeting gives cos²(θ/2): the squaring rule. The half-angle of spinors and the square of the Born rule would be the same fact seen from two sides.

This is also self-interaction in the Clifford sense: a vector times itself gives a scalar, v·v = |v|². A distinction cannot see itself directly; squaring is how it becomes visible. Along the null path, the photon is not a package that arrives and is inspected; it and the sensor reach each other across an interval with no time in it.

## Why card models stop at 2

A card model gives every pair a value at the emitter, and each detector turns its setting plus its card into Passed or Blocked. Every such model, including spinor versions with emitter-chosen half-boundaries, scores at most 2 on the CHSH test. For any one pair, Alice’s two possible results A and A’ and Bob’s two B and B’ are fixed at +1 or -1, so A(B - B’) + A'(B + B’) is always +2 or -2, and the average cannot exceed 2.

The geometric reason: with sharp pass/block boundaries and cards spread evenly, the cards on which two detectors disagree form slivers that widen in proportion to the angle. The correlation is a straight line. The quantum cosine is flat at its minimum, so entangled pairs stay locked together near 0° far more tightly than any shared card allows.

**With three settings.** Bell's first argument, in Mermin's form, gives each end the same three polarizers, at 0°, 60° and 120°, chosen at random. Equal settings always agree, so a card must carry an answer for all three, the same at both ends. Two of three two-valued answers are equal: on a 3–0 card different settings agree on all three pairs, and on a 2–1 card on one. Every card model therefore agrees at least a third of the time when the settings differ, or 5/9 counting equal settings (`local_three_ge`, `local_three_agree`). The relation gives cos² 60° = 1/4, or 1/2 overall (`trio_corr`, `trio_agree`), so no such model gives it (`no_local_three`). The proof does not assume cards. It starts from the same local models as CHSH, with results or their means in [−1, 1], and agreement at equal settings forces them to be ±1 and equal at both ends. This test needs perfect agreement at equal settings, which CHSH does not, and its margin, 1/4 against 1/3, is smaller than 2.83 against 2. In return, both ends use the same three fixed angles and the bound comes from counting.

Bell’s bound rests on four assumptions. Breaking any one allows the cosine:

1. Locality: each result depends only on the card and its own setting.
2. Setting independence: the card does not depend on the settings.
3. One definite result per run, held by each detector on its own.
4. Every pair is counted.

The Clifford-machine reading drops the third. Outcomes are relational: the fact is “same” or “different”, a single joint fact about the pair. The popular claim that Bell ruled out hidden variables is an overclaim. Bell ruled out hidden variables that are set in advance, independent of the settings and read off locally.

## No retrocausation, determinism kept

Nothing in this picture runs backward in time, because nothing needs to. A photon has no “meanwhile”: emission and detection are joined by a null interval, so they are one null-connected event, not an earlier and a later event with an influence crossing between them. A detector setting does not reach back and change a state, because there was never an intermediate state to change.

Ordinary causation holds wherever it applies. Every timelike process runs forward, no signal goes backward, and Alice’s list stays random whatever Bob does. What fails is only the assumption that each detector’s result is a value fixed by the emitted state and its own setting alone. The state is fixed at emission; the results are readings of a relation, and only their comparison is a fact.

The internal state is determined at emission and never changes. It does not depend on Alice’s or Bob’s settings: it is the relation between the two photons. The settings only decide how that relation is read. Bell correlations are often presented as an obstacle to a fixed, deterministic state; they are an obstacle only to models in which each detector’s result is fixed by that state and its own setting alone.

## What a click is

A detector fires in one port, so a click is shown as ±1, while the cancellation needs the records ap and pb
themselves. Three results settle what a click can be.

**Not two absolute bits.** If each click is fixed by its own record, with or without local chance, CHSH stays at 2
(`local_chsh_le`; models L and M of `RotorBellBench`). So the two clicks cannot both be facts settled at their own
detectors, each with a sign that means the same thing at both ends.

**One click can be, and taking it fixes the gauge.** Since only relative sign exists, one end’s click can be read
from its own record alone: the sign of the record’s bivector part, sign⟨ap⟩₂. That sign flips under p → −p, so
reading it chooses which of p and −p the photon is: it fixes the gauge. The other end’s click is then its relation to
the first, set when the records meet: the first click times the joint fact. Which end is read first is the gauge
choice and changes nothing physical. In the bench, model D reads Alice first and model E reads Bob first; the joint
fact is the same pair by pair (100,000 of 100,000), and both give cos 2Δ and CHSH 2.83. Each list is 50/50 because
p and −p are one emission: the half comes from the symmetry, not from a coin.

**The joint fact: its probability is forced, and it can be produced deterministically.**

- Forced: let the probability of “same” be any function of the relation alone such that a mixture of relations is
  read as the same mixture of readings, swapping Alice and Bob changes nothing (it reverses the relation,
  `gp_swap`), turning one polarizer by 90° exchanges “same” and “different” (it negates the relation,
  `gp_neg_right`), and equal settings always agree. Then the probability is (1 + ⟨M⟩₀)/2, the rotor rule
  (`born_of_mixture`, `born_forced`). The cosine is not chosen; it is the only rule a relation can have if the
  relation is all there is.
- Forced without assuming linearity: the mixture condition above asks for a probability at relations that are not
  unit, which no pair of settings has. Steering needs none. Alice measures with outcomes of frequency t_k and
  directions a_k; given outcome k the middle drops out and Bob's relation is a_k b. Unread, her measurement leaves
  Bob the weighted sum, the relation of Σ t_k a_k (`steer_sum`), and since Bob's relation alone averages to zero,
  a measurement that changes nothing at his end has its directions balanced, Σ t_k a_k = 0 (`steer_unread`). Ask
  his statistics to be unchanged as well: every balanced ensemble of unit relations reads 1/2 on average. That, with
  the swap of the ends and agreement at equal settings, forces (1 + ⟨M⟩₀)/2 on every unit relation, with no
  continuity assumed (`born_of_steering`, `born_steered`), and the rotor rule passes (`rotor_balanced`). The
  90° condition is now derived: it is the two-outcome measurement {M, −M}. One three-outcome family, {M, M̄, −1}
  with weights 1/(2 + 2⟨M⟩₀), 1/(2 + 2⟨M⟩₀) and ⟨M⟩₀/(1 + ⟨M⟩₀), does the rest. The correlation linear in the
  angle, which the textbook local model gives, fails the three-outcome test: the three relations at 1 and at ±120°
  have correlations 1, −1/3, −1/3, which sum to 1/3, not 0.
- Measurements with more outcomes, as readings: a local end with two outcomes applies Malus's law against its own
  record. With outcomes k, the same reading is t_k(1 + ⟨a_k p⟩₀) (`reading`). It is never negative
  (`reading_nonneg`), and it adds to 1 for every photon exactly when the measurement is balanced
  (`reading_total_iff`), so balance is not assumed: it is what makes the reading a probability. Over the source,
  outcome k comes t_k of the time (`reading_mean`). The meeting sets Bob by a rule f of the steered relation a_k b
  (`meetJoint`), and Bob's list comes out at Σ t_k f(a_k b) (`meet_bob`). Read Bob locally instead, by Malus against
  his own record, and his list is 1/2 (`bob_local`). Asking the two to agree for every balanced measurement, so that
  Bob's list is one his own record could give, forces the rotor rule (`born_of_local_list`). That request is no
  signalling; the next item derives it. With the rotor rule the meeting's joint distribution, outcome by outcome, is the quantum one for the
  measurement with effects t_k(1 + a_k·σ) on Φ⁺ (`meet_quantum`), and those effects add to the identity exactly when
  the measurement is balanced (`effect_sum`): the reading and quantum mechanics have the same measurements.
- What makes Bob's list local: one end's totality and one rule. Let one end read its photon with a rule g of its
  record, outcome k with probability 2t_k g(a_k p). A measurement on one photon has to give probabilities adding to 1,
  whatever the photon; asked of every balanced measurement, that forces g to be Malus's law, the rotor rule
  (`born_of_local_total`). Nothing about a second end enters. The middle drops out, so the relation a set end holds to
  the far outcome, (a_k p)(p b) = a_k b, has the same form as its relation to a photon, and the end reads it with the
  same rule. Then Bob's list, Σ t_k g(a_k b), is the same for every balanced measurement Alice makes
  (`no_signal_of_local_total`): no signalling is derived, not asked. The other way round, Bob read at his own end and
  Alice set at the meeting, Alice's weights 2t_k g(±a_k b) add to 1 for either of Bob's results (`set_end_total`), so
  either end can be local. The rule linear in the angle fails at the first step: a trine read with it adds to
  1 ± 1/9 depending on the photon (bench, part 4).
- Why the set end reads by the photon rule: it does not have to be told to. A set end, given the direction d the
  local end's result steers it to, gives outcome k with probability 2t_k h(a_k d) for some rule h, and it must give
  some outcome: the weights add to 1 for every direction it can be steered to and every balanced measurement it can
  make. Bob's setting is any b and his result is ±, so the steered directions are every unit vector (`steered_all`),
  and the condition on h is the condition on a photon reading word for word (`TotalReading`). It has one solution
  (`total_reading_unique`; the rotor rule meets it, `pSame_total`), so h and g are both the rotor rule because both
  are total, not because one is copied from the other. The middle dropping out is what makes the two conditions the
  same: the set end's input, a_k b, is a unit relation, as a photon's a_k p is. Bob's list is local from the set end's
  totality alone (`no_signal_of_set_total`); the bench's model U shows the linear rule failing it, its set-end weights
  missing 1 by up to 1/9. What is still taken, at both ends alike, is the form: an outcome's probability depends on the
  measurement only through its own weight and direction, the same h whatever else the measurement contains. That is
  noncontextuality, the assumption under Gleason's and Busch's theorems, and for a set end with only two outcomes it is
  what carries the rule over from the measurements with more.
- Noncontextuality, from a coin, not from the algebra. The algebra alone does not give it. The reading
  R_k = t_k(1 + ⟨r_k⟩₀) + ¼ t_k(⟨r_k²⟩₀ − Σ t_l ⟨r_l²⟩₀), r_k = a_k p the records (`ctxReading`), sees the rest of the
  list through its second moment. It is built from the algebra's own operations and is turned with the setup and blind
  to p → −p. It adds to 1 (the extra terms cancel, `ctx_total`), and it is nonnegative (`ctx_nonneg`): with
  x = ⟨r_k⟩₀, ⟨r_k²⟩₀ = 2x² − 1 and the sum is at most 1, so the bracket is at least (1 + x)²/2. It is the rotor rule on
  every polarizer, where both records square alike (`ctx_polar`), and it is unchanged when an outcome is split in two
  and added back. Yet the outcome (¼, polarizer 0) reads 0.031 apart on two lists (bench, part 5). An earlier version
  of this entry weighted the extra term by (1 − |Q|²)/32 and bounded it near p = −a_k; the constant ¼ is simpler and
  proved. What rules it out
  is a coin. A coin choosing device M with chance q, else M′, is itself a device: its list is M's weights times q
  beside M′'s times 1 − q (`mixW`, `balanced_mix`), and it reads as the chosen device scaled by the coin
  (`MixConsistent`). A device is nothing but its list, so two outcomes with equal weight and direction on one list read
  alike (`LabelBlind`). Toss a fair coin between any two devices that share an outcome: the two copies of that outcome
  on the coin's list read alike, and they read as half each device's. So an outcome reads the same on every list
  (`noncontextual`). The same coin makes the reading linear in the weight, 2t_k times its polarizer rule
  (`reading_form`, using that no outcome of a balanced measurement weighs more than ½, `weight_le_half`). With
  totality that gives the rotor rule (`born_of_mixing`). The contextual reading fails exactly here: it reads the coin's
  list by the mixed Q, not by the chosen device's.
- Why a device is its list: half of it is the meeting principle, half is not, and the half that is not only matters
  for devices the plane cannot build. `LabelBlind` is what a reading from records gives. A record carries no name of
  the device, the coin or the entry that formed it, so a reading that sees only the weighted records, relabelled
  freely (`FromRecords`), is label-blind and relational at once (`labelBlind_of_records`, `relational_of_records`).
  `MixConsistent` is not given by that: `ctxReading` reads from records too (`ctx_records`), and a fair coin between
  the polarizers at 0 and 45° reads 1/16 away from the chosen one halved (`ctx_not_mix`), while the rotor reading is
  consistent with coins (`rotor_mix`). So among readings from records, consistency with coins is exactly what picks
  the rotor rule. And it only bites beyond polarizers. Every device a coin builds from polarizers (`PolarCoin`) has
  third moment Σ t_k a_k³ = 0 (`polarCoin_m3`); the trine has 1 (`trine_m3`), so it is not such a device
  (`trine_not_polarCoin`). On polarizers and their coins, any rule with h(M) + h(−M) = 1 is total
  (`polarCoin_total`), the rule linear in the angle included, so they force nothing. This is the plane's version of
  why Gleason's theorem needs three dimensions and Busch's needs unsharp measurements. The devices that force the rule
  are those that optics builds with interfering paths, not coins. Why such a device is its list is a question about
  polarization and path together, which the plane model does not yet have.
- Deterministic: the records carry the photon’s phase as well as the relation. Read from both,
  u = frac((arg(ap) − arg(pb))/2π) = frac((2φ_p − φ_a − φ_b)/2π) is uniform over the source, unchanged by p → −p
  and the same from either end. “Same” iff u < ⟨R⟩₀². With this rule model D has no random draw anywhere but the
  source, and still gives cos 2Δ at every angle, CHSH 2.83, and each list 50/50 and blind to the far setting.

**So a click is the reading of the relation from one end.** Each end’s click is definite in that end’s own sign
convention, read from its own record. Sign conventions at two ends are related only through the photon, whose sign is
a gauge, and the meeting of the records relates them; the joint fact is that relation. Given the photon, everything
is determined: the records, the click read first, and the joint fact.

**What it costs.** One end’s click has no sign relative to the other’s until the records meet. That is the one place
this departs from “each detector holds its own result”, and `local_chsh_le` says some such departure is needed for
the cosine. It is the least one: one click, either one, by gauge choice. The reading is close to relational quantum
mechanics and to “parallel lives” (Brassard and Raymond-Robichaud), where results become definite relative to one
another when they meet; what this structure adds is the gauge as the reason, the forced rule, and a deterministic
meeting.

## A deterministic meeting for three records

The same account of a click carries over to GHZ, and the meeting again draws nothing but the source.

**Setup.** The source emits three photons whose product is 1, (p, q, (pq)⁻¹). Each detector holds only its own setting
and its own photon, and its record is the setting rotor times the photon: A, B and C. Comparing them multiplies them,
and the middle drops out, ABC = a b c (`ghz_compare`).

**The gauge has two signs.** Flipping any two of the three photons keeps their product 1, so it is the same emission.
Flipping one alone is not. So there are two free signs, not one, and two clicks can be read locally: x = sign⟨A⟩₂ and
y = sign⟨B⟩₂, each from its own record alone. Each reading fixes one of the two signs.

**The meeting.** The joint fact, “the product is +1”, is set when the three records are compared. Its number is read
from the records’ doubled phases, u = frac((arg A² + arg B²)/2π), which no sign flip of a photon changes. The fact
holds iff u < ⟨R⟩₀², with R the rotor of ABC; the rotor rule gives (1 + cos(φa + φb + φc))/2 (`ghz_prob`). The third
click is z = x·y·(fact ? +1 : −1), so the three clicks multiply to the fact (`ghzMeet_product`).

**Why it gives quantum mechanics.** The gauge moves any two of the three clicks through all four sign patterns, and
keeps every doubled phase and the comparison, so it keeps the fact (`ghzFact_ab`, `ghzFact_ac`, `ghzFact_bc`). Any
two clicks read alone are therefore even given the fact, over any source closed under half turns (`ghzMeet_even_ab`,
`ghzMeet_even_ac`, `ghzMeet_even_bc`). Over a uniform source u is uniform, so
P(x, y, z) = ¼ · P(fact = xyz) = (1 + xyz cos(φa + φb + φc))/8, the quantum joint distribution for (|000⟩ + |111⟩)/√2
with settings in a plane. Every single list and every pair of lists averages to zero and is blind to the far
settings.

**Mermin’s settings are certain in the meeting itself.** At XXX the rotor rule is 1 and at XYY, YXY, YYX it is 0, and
u lies in [0, 1), so the fact holds or fails for every emission, not only on average (`ghzMeet_mermin`). There is no
coin to come up wrong.

**Any two ends may be the local ones.** The fact is a function of the three records, so the same fact serves
whichever two ends are read locally, and the set click follows the third record under the gauge: kept when the other
two flip, flipped with its own photon (`ghzZ_ab`, `ghzZ_ac`, `ghzZ_bc`).

**What it costs.** One click of the three has no sign relative to the others until the records meet; two of three
are local facts. With two ends it was one of two. The pattern, one click set per meeting and the rest local, one per
gauge sign, is what the three-record case shows; n records are not done. The fact’s number names two of the three
records (A and B). Any function of the doubled phases would do, since the gauge changes none of them, but no
symmetric one with a uniform distribution is written down.

## GHZ with settings out of the plane

The plane meeting extends to settings anywhere on the sphere. A setting is a Bloch direction n = (w, z): w is its
part in the plane and z its part along the axis.

**What quantum mechanics asks.** For (|000⟩ + |111⟩)/√2,

P(x, y, z) = (1 + xy z₁z₂ + xz z₁z₃ + yz z₂z₃ + xyz Re(w₁w₂w₃))/8 (`ghz_sphere_quantum`).

Every single list is still random. Out of the plane, though, pairs are correlated along the axis: E(xy) = z₁z₂. With
all three settings on the axis the three results always agree (`sph_axis_agree`). The three together carry the plane
relation Re(w₁w₂w₃), which is cos(φa + φb + φc) when the settings lie in the plane.

**The photons are a symmetry of the relation.** The source draws a random symmetry of the state and applies it:
- rotations about the axis by t₁, t₂, t₃ with t₁ + t₂ + t₃ = 0 (`ghz_phase_symm`);
- with probability ½, the half turn of all three about e₁ (`ghz_flip_symm`), written λ = −1.

A record is the setting seen through its photon. Its plane part is e^{it}w (or e^{it}w̄ after the half turn), and
its axis part is λz. The setting is held as a rotor, so the record's phase survives at the poles. The meeting reads
from the records exactly what the settings would give, whatever the photons were:
- the plane parts multiply and the photons drop out, Re(w₁′w₂′w₃′) = Re(w₁w₂w₃) (`sph_compare`);
- the axis parts compare as the settings do, zⱼ′zₖ′ = zⱼzₖ (`sph_axis_compare`, `sph_records`).

**Two clicks can be local.** Each local end applies Malus's law against its own record's axis part. Its click is +1
iff frac(phase/2π) < (1 + z′)/2, using the record's own phase as its only number. Because the half turn is shared,
this gives exactly the quantum pair distribution, (1 + xy z₁z₂)/4 (`sph_pair_local`, `sph_pair_quantum`). The pair
is correlated through the shared λ, the "which branch" of |000⟩ and |111⟩. That is possible because GHZ's two-party
marginals are classical mixtures. In the plane, where z′ = 0, the click is the old sign⟨A⟩₂.

**The meeting sets the product.** The rule for "xyz = +1", given the two local clicks, is

P = ½ (1 + (y z₁z₃ + x z₂z₃ + Re(w₁w₂w₃))/(1 + xy z₁z₂)).

The local pair's distribution times this rule is the quantum joint (`sph_meeting`).
- **It is the rotor rule.** Given their results, the two local clicks steer the third photon to a direction m: C's
  click is +1 with probability (1 + n₃·m)/2. P is the rotor rule (1 + n₃·m′)/2 against m′ = xy·m, and m is a unit
  vector (`sph_steer_unit`, `sph_fact_eq`), so
  the rule is a probability (`sph_fact_bound`).
- **The dice.** The meeting's number is u = frac(r_A + r_B). Here r is what is left of a local record's phase inside
  the interval its click chose, rescaled to [0, 1); it is uniform and independent of the click.
- **In the plane it reduces exactly.** The rule becomes the rotor rule of the comparison (`sph_plane`), and the
  residual becomes the doubled phase. So with λ = +1 this is the plane meeting to the last click.

**What changes, and what it costs.**
- **The click is no longer the gauge-fixing sign.** Off the plane, a half turn of two photons does not flip a local
  click, because the threshold is no longer at ½. The half turn is still a symmetry of the state, and the statistics
  are unchanged.
- **What drops out at the meeting.** The meeting needs the plane product and the pairs' axis products. Both are read
  from the records alone, and both are what is left once the photons drop out.
- **Prior art.** Producing a three-party distribution by computing the last output from the other two outputs is a
  known construction; any distribution whose pair marginals are local can be made that way if the settings are
  known. What is particular here: the meeting never sees the settings, only the records; the photons are exactly the
  state's symmetries; the local clicks are Malus's law against the clicker's own record; and the rule is the rotor
  rule against the steered direction.

## n records

The meeting extends from three records to any number n of them.

**What quantum mechanics asks.** For (|0…0⟩ + |1…1⟩)/√2 with settings nₖ = (wₖ, zₖ) anywhere on the sphere,

P(x) = (∏(1 + xₖzₖ) + ∏(1 − xₖzₖ))/2ⁿ⁺¹ + (∏xₖ) Re(w₁⋯wₙ)/2ⁿ.

The state has only its two corners, |0…0⟩ and |1…1⟩, so a product of projectors is read on their four corner
entries (`nQuantum`; for three records it is the earlier formula, `nQuantum_three`).
- **Diagonal part.** The two products are a classical mixture of "all along +z" and "all along −z".
- **Corner part.** The last term is the plane relation, the product of all n plane parts.

**The meeting reads it from the records.** As before, the photons are rotations about the axis whose product is 1,
plus a shared half turn of all n. These photons drop out of the plane product (`n_compare`). The half turn swaps the
two corner products and leaves the distribution unchanged (`n_records`). What the meeting uses from the axis parts are
products of an even number of them, which the half turn does not change.

**All ends but one can be local.** Drop any one record. The remaining n − 1 ends' quantum distribution is exactly the
classical mixture: Malus's law against each record's own axis part, with the half turn shared (`n_local`). The corner
term averages out over the dropped end's result. So n − 1 clicks are read locally, each from its own record, as for
three. This is possible because every proper subset of GHZ's ends is classically correlated.

**The last end is set at the meeting.**
- **The rule.** Write a = xₖzₖ′ over the local ends, A = ∏(1 + a), B = ∏(1 − a) and s = ∏xₖ. Then
  P(product of all = +1) = ½ (1 + (z′ s (A − B) + 2 Re(w₁′⋯wₙ′))/(A + B)), with z′ the set end's axis part.
- **The last click.** It is s times the fact. The meeting's number is the sum of the n − 1 local residuals, mod 1.
- **Exactness.** The local distribution times this rule is the quantum joint (`n_meeting`).
- **It is the rotor rule.** The rule is the rotor rule against the direction the local clicks steer the last photon
  to, times s. That direction is a unit vector, since (A − B)² + 4|w₁⋯wₙ₋₁|² = (A + B)² (`n_steer_unit`), so the rule
  is a probability (`n_fact_bound`).
- **Special cases.** In the plane the rule is the rotor rule of the comparison (`n_plane`). For n = 3 it is the
  earlier meeting.

**Mermin's polynomial.** Put every end at X or Y, and sum (−1)^m ⟨x₁⋯xₙ⟩ over the settings with 2m ends at Y.
- **The meeting.** Every term is certain, so the sum is 2ⁿ⁻¹.
- **Local values.** If every result is a local ±1 value (aₖ at X, bₖ at Y), the sum is exactly Re ∏(aₖ + bₖ i)
  (`mermin_n_expand`). Each factor has length √2, so the sum is at most 2^(n/2) (`mermin_n_local`); the known sharp
  bound is 2^⌊n/2⌋.
- **The gap.** It grows exponentially: 4 against 2 for three records, 128 against 16 for eight.

**For two records.** With n = 2 the rule gives a two-record meeting that reads one click and sets the other, the
number coming from the local record alone. Model D of `RotorBellBench` takes its number from both records; both are
correct. The state (|00⟩ + |11⟩)/√2 with spin settings has correlation cos(φ₁ + φ₂) in the plane. That is the
polarization picture's cos 2(α − β) with one end mirrored.

## What local means here

“Locality” names several different conditions, and the model meets some of them and not others. Which result counts
as nonlocal depends on which one is meant.

| Condition | Statement | The model |
|---|---|---|
| No signalling | No list depends on a far setting | Meets it: every proper subset of the ends has a distribution independent of the other settings (`relJoint_marg_left`, `n_local`) |
| Relativistic causality | Every event depends only on what lies in its past light cone | Meets it: a local click depends on its own setting and photon; the relation depends on records that reach the meeting no faster than light |
| Setting independence | The source does not depend on the settings | Meets it: the photons are drawn before and apart from any setting |
| Bell's factorization | Given the shared variables, the joint probability of the results is the product of each detector's own | Fails, and must (`local_chsh_le`, `mermin_local`, `mermin_n_local`), if the results are facts at the detectors |

**Where the outcome is.** Bell's factorization concerns results located at the detectors. Its derivation assumes
that every detector's result is a definite fact there, at the time it fires (the third assumption of “Why card models
stop at 2”). The model does not locate them so. All but one of the results in a run are facts at their own
detectors. The relation that fixes the last one is an event at the meeting of the records, and that meeting lies in
the common future of the detections. Every event in the model, the meeting included, depends only on what lies in its
own past light cone. By the light-cone standard the model is local. It is consistent with Bell's theorem because it
does not put every result at its detector, not because something crosses between the detectors.

**Why the outcome can be put there.** In the plane this follows from the algebra, not from a choice of words. Only
relative sign exists: p and −p are one emission, and replacing one by the other flips the sign of a single record
(`gauge_alice`, `gauge_bob`), so a single click's sign is not gauge invariant (`sign_gauge`). Bell's factorization
asks for a joint distribution built from single-detector signs, a quantity that is physical only up to that gauge.
Only the comparison, (ap)(pb) = ab, is invariant (`gauge_compare`). Off the plane a single sign is not a gauge, and the
support is sharper: the statistics are local facts (the branch part) plus a relation of all the ends that no proper
set of ends can see, whose sign at one end is a gauge (“A result at one end, off the plane”, `n_drop_any`).

**What this does not claim.** It does not deny that the correlations violate Bell's inequality; they do, and any
model of them has to give up one of its premises. The premise given up here is that each result is a definite fact at
its detector, relative to every other, when it fires. The objection to expect is that Bob's detector fires at a place
and a time, and what it shows looks like a fact there; on that view the model gives up single definite outcomes, not
locality. The model's answer is in “What a click is”: Bob's click is definite in Bob's own sign convention, that
convention is tied to Alice's only through the photon, and their relation is a fact only when the records meet. This
is the position of relational quantum mechanics (Smerlak and Rovelli's “Relational EPR”), of Deutsch and Hayden's
Everettian account and of Brassard and Raymond-Robichaud's “parallel lives”, each of which calls itself local on the
same ground.

**The claim, worded to stand.** A local model: no event depends on anything outside its past light cone, and nothing
acts faster than light or backward in time. It is consistent with Bell's theorem because the relation between the
results is an event at the meeting of the records, not a fact at each detector. That meeting is nothing more than the
comparison of the records ("The meeting is the comparison").

## A result at one end, off the plane

In the plane a single click's sign is a gauge. Off the plane it is not, so the question is what a single result is
there. The answer splits the statistics in two (`nQuantum_parts`):

P(x) = ½ ∏(1 + xₖzₖ)/2 + ½ ∏(1 − xₖzₖ)/2  +  (∏xₖ) Re(w₁⋯wₙ)/2ⁿ.

**The branch part.** The source's half turn picks a branch, + or −, half the time each. In that branch every end
reads its own setting against the shared axis by Malus's law, (1 ± xₖzₖ)/2. Given the branch, this part is a
product of one factor per end, each depending only on its own setting. So it is a local hidden-variable model, it
meets Bell's factorization, and its content is a local fact at each detector. This is the axis content of a result:
its correlation with the branch is zₖ, and it is not a gauge. Flipping one result changes the pair distribution
(1 + xⱼxₖzⱼzₖ)/4 unless zⱼzₖ = 0 (`sph_flip_one`).

**The plane relation.** The last term is a relation of all n ends. Its sign at any one end is a gauge: flipping any
two results leaves it (`corner_flip`). No proper set of ends sees it at all. Dropping any one end, whichever it is,
leaves exactly the branch part (`n_drop_any`). It carries all of the violation of Bell's and Mermin's inequalities.

**So a result at one end is a local fact plus a share of a relation.** The local fact is the end's reading of the
shared branch. The share of the relation is visible only when all n records are compared, and its sign at one end is
a gauge.
- **In the plane.** zₖ = 0, so the branch part is a fair coin and carries nothing. A result is then only its share of
  the relation, which is why every pair of results is a gauge there (`n_flip_plane`).
- **On the axis.** The plane part vanishes and every result is a local fact.
- **In between.** The tilt of the setting, zₖ, measures how much of a result is local fact.

**The set end.** In the meeting, n − 1 ends are local, and their results are their branch readings in full. The set
end's result is fixed at the meeting by Malus's law averaged over what the local results say of the branch, the
posterior A/(A + B) (`n_posterior`), plus the plane relation (`n_fact_posterior`).
- **Against the hidden branch.** Its correlation with the branch is weaker than zₖ: 0.47 against 0.62 in the bench.
  It reads the branch only through the others.
- **Against everything observable.** No observation of fewer than all n ends can tell it from a local end. Every
  proper set of ends, the set end included, has the branch part's distribution (`n_drop_any`, and exactly in the
  bench). The difference shows only in the full comparison, which is the event the meeting is.

**What this gives the locality question.** Off the plane the support is no longer that a single sign is a gauge. It
is this: the only content the meeting adds is the plane relation, which no proper set of ends can see, and whose
sign at one end is a gauge. Whatever any subset of detectors can observe is fully accounted for by local facts. The
departure from local facts lives only in the comparison of all the records, and that comparison is where the model
puts it.

## The meeting is the comparison

Emission and each detection are joined by a null interval, so for the photons they are one instant ("Photons as
rotors, pairs as one relation"). The pair's state is fixed once, at emission, and never changes, so nothing happens
between the detectors and each list alone stays random (`alice_mean_zero`, `bob_mean_zero`). That does not by itself
say where the correlation is.

**A correlation is seen only by comparing.** The statistics depend on a·b, both settings together, but a·b is in
neither list. A correlation is not a property of Alice's record or of Bob's. It exists only when someone holds both
records side by side. That comparison takes place in the common future of the two detections, and the records reach it
by ordinary means, no faster than light. It is all that the "meeting" of this document is: not a special event and
not an influence between the detectors, only the ordinary act of bringing the results together.

**Comparing alone cannot make the correlation.** If each click were an absolute ±1, fixed by the emitted state and its
own setting, comparing the lists later would change nothing. The lists are what they are, and CHSH stops at 2
(`local_chsh_le`). Bringing the results together shows a correlation; it cannot create one the lists do not hold. So
the comparison carries the correlation only together with this: **each click is definite in its own convention.**
Bob's +1 is +1 against his own record, and only the photon ties his sign to Alice's.
- **In the plane** a single sign is pure gauge, p and −p being one emission (`gauge_alice`, `gauge_bob`,
  `sign_gauge`). The relative sign of the two records does not exist until they are compared, and only the comparison
  is invariant (`gauge_compare`).
- **Off the plane** a click is a local fact, its reading of the shared branch, plus a share of the all-ends relation
  that only the full comparison shows ("A result at one end, off the plane", `n_drop_any`).

**The picture.** The emitted state is fixed at emission, one instant for the photons. The relation between the
results is realized when the records are compared. Nothing travels between the detectors, nothing runs backward, and
no event depends on anything outside its past light cone.

**The reading this replaces: the null zigzag.** If every click were an absolute fact at its detector, the other setting
would have to reach each result some other way. The only path the null intervals offer is the zigzag A ← E → B, back
along one photon to the source and forward along the other, with zero proper time on each leg: Costa de Beauregard's
zigzag, close to the locally mediated retrocausal models of Price and Wharton. It costs three things.
- It must be tied to the photons actually emitted. Any two spacelike events have points on the boundaries of both
  their past light cones, so a zero-interval path alone would connect everything to everything.
- It gives up that a result depends only on its past light cone, unless a photon's null path counts as a connection.
- In coordinate time it runs backward along one leg.

None of that is needed once a click is definite only in its own convention. The zigzag is kept here only as the
reading forced on a model whose clicks are absolute facts.

## W states

W, (|001⟩ + |010⟩ + |100⟩)/√3, is the other kind of three-particle entanglement. It cannot be turned into GHZ by
operations at each end, and the rotor picture shows why: its relations are pairwise, not three-way.

**What quantum mechanics asks** (`w_quantum`). With settings nₖ = (wₖ, zₖ),

P(x) = (1 + Σ xₖzₖ/3 + Σⱼ<ₖ xⱼxₖ ((2/3) Re(wⱼw̄ₖ) − zⱼzₖ/3)
          + x₁x₂x₃ (−z₁z₂z₃ + (2/3)(z₁ Re(w₂w̄₃) + z₂ Re(w₁w̄₃) + z₃ Re(w₁w̄₂))))/8.

- **Each end alone** follows Malus's law at a third of the strength, ⟨x⟩ = z/3 (`w_single`). It leans toward |0⟩ and
  is random in the plane.
- **A pair** carries a relation, (2/3) Re(wⱼw̄ₖ), which is (2/3) cos(φⱼ − φₖ) in the plane, and −zⱼzₖ/3 along the
  axis (`w_pair`).
- **The three together** add only the axis part times a pair's relation. No term involves all three plane parts at
  once.
- **For contrast.** GHZ's relation is the product of all n plane parts, which no pair sees; W's are relations of
  pairs, which every pair sees.
- **Bell's inequalities.** A pair alone breaks no CHSH inequality: the most it reaches is 2√(8/9) = 1.886, by
  Horodecki's formula. The three together break Mermin's, reaching 3.046 against the local bound 2.

**Its symmetries, and the photon.** W's local symmetries are a common rotation about the axis by one angle t, the
same at every end (`w_phase_symm`). Among diagonal operations nothing else works (`w_diag_symm`), and there is no
flip. So the source emits a single angle, shared by all three, and each record is its setting seen through it.
- **The middle drops out.** The photon drops out of every pair, Re((t wⱼ) conj(t wₖ)) = Re(wⱼw̄ₖ) (`w_compare`), in
  the same way it drops out of Alice's ap and Bob's pb: one record against the reverse of the other.
- **The records suffice.** The meeting reads the whole distribution from the records (`w_records`).

**Only one end can be local.** On the axis, W never has two ends both −, yet each end is − a third of the time
(`w_poles`).
- **Why two clicks can't do it.** Suppose two clicks are each read from their own record of a shared photon. As the
  detectors' frame phases vary, the − region of one sweeps across the other's, so for some pair of frames both are −
  together. The frame phase of a setting on the axis is physically meaningless, so W's statistics cannot depend on
  it. Hence no two ends can be read locally (`w_two_local_impossible`; in the bench, two Malus clicks give P(−,−) up
  to 0.33 where it must be 0).
- **The meeting.** One end is read locally, by Malus's law at a third of the strength, leaving a residual. The other
  two are set together at the meeting: the residual chooses their pair of results from the quantum conditional
  distribution, computed from the records (`w_cond_sum`).

**Why GHZ allows n − 1 and W only one.** GHZ's classical part along the axis is one bit: all |0⟩ or all |1⟩. A
symmetry of the state, the half turn of every end, carries that bit, and that is what let n − 1 ends read the shared
branch locally. W's classical part is which end holds the 1, a three-valued fact. No local symmetry of W carries it,
since exchanging ends is not an operation at the ends, so the photon cannot share it among the detectors. The cost
of the meeting is set by the state's symmetries: one result per run for GHZ, two for W.

**Beyond the symmetry principle.** With hidden variables not drawn from W's symmetries, two ends might still be
local. That would need a local model of W's two-particle state, ⅓|00⟩⟨00| + ⅔|Ψ⁺⟩⟨Ψ⁺|, for every pair of
measurements. That state breaks no CHSH inequality, and an LP search over two and three settings per end found no
Bell inequality it breaks. Whether such a model exists is not settled here.

## Polarization and path together

The devices that force the rule, like the trine, are not coins of polarizers (`trine_not_polarCoin`). In optics they
are built from polarization and path. The photon enters on two polarization modes and meets beam splitters, wave plates
and empty paths, and each output mode ends in a detector. The model here keeps that shape:

- **The state** is a real unit vector over modes. The photon's linear polarization is the half-angle g (p = g²) on the
  first two modes, with nothing on the paths. Real amplitudes suffice for linear polarization.
- **A device** is an orthonormal set of rows, one per detector. Detector k receives the amplitude z_k = u_k · ψ.
- **Detectors are local.** A detector sees only the amplitude that reaches it, so it clicks with chance G(z_k), the
  same G for every detector.
- **An amplitude's sign is a gauge**, G(−z) = G(z), as only relative sign exists.

What follows (all in [`Rotors.lean`](../Rotors.lean)):

- **The rule is forced** (`path_born`). If the clicks add to 1 for every state on three modes, and on four (an empty
  path added), then G(z) = z². Three modes alone leave G(z) = αz² + (1 − α)/3. The empty path, a detector nothing
  reaches, fixes α = 1. No continuity is assumed: G ≥ 0 makes the rule monotone, which squeezes it onto z². This is
  Gleason's three dimensions, met with paths, for detectors that read their own amplitude.
- **A device reads as its list** (`path_reads_entry`). Let detector k's row have polarization part c (a complex number)
  and anything at all on the paths. Its amplitude is ⟨c̄ g⟩₀, because the photon is not on the paths. It reads
  (|c²| + ⟨c̄² p⟩₀)/2, a function of the list entry c² = 2t_k a_k alone. With t = |c|²/2 and a = c²/|c|² that is the
  rotor reading t(1 + ⟨a p⟩₀) (`path_rotor`), and it is the plane's ⟨R⟩₀² rule seen one level down: the amplitude is
  the scalar part of the half-angle relation.
- **Noncontextuality is derived** (`path_noncontextual`). Two detectors with the same entry read alike, in any devices,
  whatever their rows hold on the paths. What the plane had to assume follows here from the locality of detectors and
  from the photon not being on the paths.
- **A coin is a beam splitter** (`path_coin`). Sending the photon to a device with amplitude √q multiplies its entries,
  and so every reading, by q. That is `MixConsistent`, now derived, and the coin's device is the mixed list.
- **Devices exist exactly for balanced lists** (`frame_iff_balanced`). The polarization parts of the rows are the
  first two rows of an orthogonal matrix, so they must be orthonormal, which holds iff Σ|c_k|² = 2 and Σ c_k² = 0,
  that is, Σ t_k = 1 and Σ t_k a_k = 0. Naimark's theorem completes any such pair of rows to a device with n − 2 paths
  (standard, not formalized here).
- **The trine with one extra path** (`trineRow_orthonormal`, `trine_path_reading`). The rows
  (√(2/3)·h_k, √(1/3)) with half-angles h_k = 1, ω, ω² (ω = e^{2πi/3}) are orthonormal, and each detector reads
  ⅓(1 + ⟨a_k p⟩₀) with a_k = h_k², the trine. The polarizers at 0°, 120° and 240° are those at 0°, 60° and 120°.

So the chain from the plane closes. Its last assumptions, that an outcome reads only its own entry and that a coin's
device is the mixed list, are now consequences of what a detector is. What is taken instead is plainer: a detector
reads its own amplitude (locality), the sign of an amplitude is a gauge, and detectors add to 1 on three modes and with
an empty path.

## Two photons, each with paths

The path model above has one photon. The Bell pair needs two, each with its own polarization modes and paths, and a
detector at either end with any row at all. The pair is (|HH⟩ + |VV⟩)/√2 on the polarization modes, with nothing on
the paths, written as photon g at both ends plus photon ig at both ends, over √2. What follows is in
[`Rotors.lean`](../Rotors.lean).

- **An amplitude is the scalar part of a record** (`amp_row`). A detector with polarization part c receives ⟨c̄ g⟩₀,
  the agreement part of the half-angle relation between its row and the photon. In any number of modes the amplitude
  u · ψ is the symmetric part of the geometric product uψ by definition. The photon is not on the paths, so its record
  is the polarization part alone.
- **The middle drops out with paths** (`pair_records`, `pair_middle`, `pair_indep`). The pair's amplitude at Alice's
  detector and Bob's together is ⟨(c̄ g)(ḡ d)⟩₀/√2, the scalar part of the compared records, so the photon meets
  itself as on the plane. What is left is ⟨c̄ d⟩₀/√2, the relation between the two detectors' polarization parts.
  Neither the photon that names the pair nor anything either row holds on its paths reaches it.
- **The rule is forced as for one photon** (`pair_born`). The two photons' modes together are modes, and the pair is a
  unit state over them, so a coincidence that reads G of its joint amplitude and is total on every state reads the
  square. This is the meeting: the joint amplitude is the compared records, not either detector's own.
- **It is the plane's meeting** (`pair_sq`, `pair_rotor`, `pair_meet`). In list entries the pair reads
  t s (1 + ⟨a b⟩₀), with t, a from Alice's entry and s, b from Bob's. Against a polarizer at Bob it is
  t ⟨R⟩₀² of the relation a b, the left side of `meet_quantum`. Each end reads its entry alone, so both ends are
  noncontextual at once, which the plane could not give.
- **No signalling, and total** (`pair_marginal`, `pair_total`). Over any device at Bob, Alice's detector reads |c|²/2,
  the weight it has on one photon alone, and the pair adds to 1 over any two devices. The trine at both ends is covered.

So the plane's pair survives the larger system: the path model's devices, which force the rule, read the Bell pair
exactly as polarizers did, and the paths drop out with the photon.

### Two photons at a beam splitter

The same model gives a second experiment with no new parts. Two photons enter a beam splitter from opposite ports, one
with polarization g and one with h. The splitter is real and orthogonal, with transmission τ and reflection ρ,
τ² + ρ² = 1. A coincidence leaves one record at each output. Two histories leave the same records: each photon
transmitted, or each reflected. Records carry no label, as for one device's entries (`labelBlind_of_records`), so the
meeting cannot tell the histories apart. A detector reads the whole amplitude that reaches it, as with paths, so the
two add before the square, with a swap sign s, s² = 1.

- **The coincidence** is τ⁴ + ρ⁴ − 2s τ²ρ² ⟨ḡ h⟩₀² (`hom_coinc`). The cross term is the two photons' own relation,
  its scalar part squared. With labels the histories add as chances and give τ⁴ + ρ⁴ whatever the polarizations
  (`hom_labelled`). Crossed polarizations leave distinct records and give the labelled value too (`hom_crossed`).
- **Both at one output** is x²y²(1 + s⟨ḡ h⟩₀²) (`hom_bunch`), and coincidences and bunchings add to 1 for either
  sign (`hom_total`).
- **Hong–Ou–Mandel** (`hom_balanced`, `hom_dip`). At a balanced splitter, with s = 1, the photons part with chance
  ½(1 − ⟨R⟩₀²) of the relation between their polarizations: half the complement of Malus's law between the two
  photons. Identical photons never part. How far they are told apart is how far their relation is from agreement.

The reading does not fix s. Photons take s = 1; s = −1 gives the opposite, photons that always part at a balanced
splitter with equal polarizations and never share a record. Which sign a kind of particle takes is an input here.

## The delayed-choice eraser

The puzzle: a signal photon passes two paths and lands. Its partner, the idler, is read later. If the idler is read
so that it names the signal's path, the signal shows no interference; if it is read so that it cannot, interference
appears. The later choice seems to reach back and decide what the signal did.

In this reading nothing reaches back, because the signal never did anything the choice could change. The pair is
(|A a⟩ + |B b⟩)/√2: signal on path A with the idler on a, or B with b. That is the Bell pair with paths in place of
polarization. The signal ends at a balanced splitter with phase e between its paths, and its record there is fixed when
it lands. The idler is read on any device, and a device row (α, β) over a and b says how much it reads each.

What follows is in [`Rotors.lean`](../Rotors.lean). A phase needs complex amplitudes, so rows here are complex, and the
rule is the square of the amplitude's size, derived from the real path rule below (The complex rule).

- **It is the Bell pair on paths** (`eraser_pair`). With real rows the joint amplitude is ⟨c̄ d⟩₀/√2, the relation
  between the two rows, so the middle drops out as for polarization.
- **The signal alone shows no fringe** (`eraser_signal`). Over the idler's two outcomes, whatever device it meets, the
  signal detector reads half its weight, the same at every phase. The signal's list is the same whether the idler is
  read for the path, read to erase it, or never read.
- **Sorted by the idler's records** the signal reads (|α|² + |β|² + 2s⟨e ᾱ β⟩₀)/4 (`eraser_sorted`): a fringe of
  visibility 2|α||β|. Read for the path, (α, β) = (1, 0) or (0, 1), the sorted lists are flat, ¼ at every phase
  (`eraser_which_path`). Read on (a ± b)/√2, they are a fringe and its complement, (1 ± s⟨e⟩₀)/4, which add back to
  the flat ½ (`eraser_fringe`).

No time order enters any of this: every chance is a function of the two rows, so it makes no difference which record
was made first. The fringe is not in the signal's records. It is in their comparison with the idler's, and what the
idler is read on chooses which comparison is made. "Erasing" is sorting: the fringe and the antifringe were in the
signal's flat list all along, and only the idler's records can split it. This is the meeting is the comparison
again, with paths in place of polarization.

The visibility 2|α||β| and the path knowledge ||α|² − |β|²| satisfy V² + D² = 1 for a unit row: how much the idler's
reading names the path is exactly how much fringe it cannot sort out. That is the standard complementarity relation,
here a property of the idler's row alone.

### The complex rule

The path rule was forced for real amplitudes. A phase between paths makes amplitudes complex, and the rule for them
follows without a new assumption.

Only relative phase exists. Turning the whole state by a phase u, |u| = 1, turns every amplitude by u, and nothing
can tell, so a reading of one amplitude is unchanged by any phase. The sign gauge of real amplitudes is the phase −1,
so this is that gauge with the whole circle in place of two signs.

- **The complex rule is the real one** (`complex_born`). A rule for complex amplitudes that is total on real states,
  nonnegative and blind to phase is |z|². A phase takes any amplitude to its size, which is real, and there the path
  rule is already forced (`path_born`). No totality on complex states is assumed, and |z|² has it.
- **The eraser's rule, derived** (`eraser_born`). The joint amplitude of unit rows is at most 1 (`eraserAmp_le`), so
  such a reading of it is the eraser's chance.

### Phase as real modes

That still takes a phase between paths to be a complex number. It need not be one. Give each path two real modes, as
the photon has two polarization modes, and a complex amplitude is just the pair of real amplitudes on them. A phase e
turns each path's pair by its angle: a rotation of that path's plane, with i the quarter turn e₁₂ (`gp_e12`). That is
what a polarization rotator does to the polarization modes, so a path's phase is built from the same parts.

- **A complex amplitude is two real ones** (`amp_two_modes`). ⟨u, ψ⟩ has real part the real amplitude of row u and
  imaginary part that of row iu, the same row turned a quarter in each path's plane.
- **Complex devices are real devices** (`orthogonal_two_modes`, `rinner_self_two_modes`). Complex rows are
  orthonormal exactly when their real rows u and iu are, so every complex device is a device of the real path model.
- **A detector on a path reads both its modes** (`two_modes_born`). It clicks for either of the path's two modes,
  whose clicks exclude each other, so by the real path rule it reads G(Re z) + G(Im z) = |z|².
- **Phase-blindness is derived** (`two_modes_phase`). A phase turns the pair, and the detector reads the pair's
  length. The eraser's chances follow from the real rule alone (`eraser_two_modes`).

So the phase gauge that `complex_born` assumed is a consequence here, and complex numbers are notation for a plane per
path. The rule rests on the real path rule throughout.

## Aharonov–Bohm: the loop is the comparison

The puzzle: an electron goes round a solenoid by two arms, which meet at a detector. The magnetic field is zero on both
arms, yet the fringe moves with the flux inside. The potential seems to act where the field does not.

This document began from the potential: it has no absolute value, so only differences are physical (Why
distinctions are directional). Taken at its word, that resolves the puzzle. A potential here is a set of link
relations: a unit complex number U between neighbouring sites, the phase a path picks up on that link. A site has no
phase of its own. Each site picks its own reference g, and a link then reads g U ḡ′, the reference at its start
times the relation times the conjugate of the reference at its end. That freedom is the gauge, as the photon's sign
is in the Bell meeting. What follows is in [`AharonovBohm.lean`](../AharonovBohm.lean).

- **The middle drops out** (`transport_regauge`). Along a path the interior sites' references cancel, ḡ g = 1, and
  only the ends' remain. This is (a p)(p b) = a b with a site in place of the photon.
- **An open path carries nothing** (`open_pure_gauge`). Every arm alone can be gauged to links of 1. Nothing on one
  arm is a fact.
- **A loop carries one number** (`loop_regauge`, `loop_pure_iff`). Round a closed loop the two ends are one site, so
  the transport is gauge invariant, and the loop can be gauged away exactly when its transport is 1.
- **The fringe is the loop's rotor rule** (`ab_fringe`). The two arms' transports P and Q share their ends, and the
  detector reads the two histories added, |(P + Q)/2|². That is ⟨R⟩₀² of the relation Q̄ P, the loop out along one
  arm and back along the other: the same rule as the Bell meeting. With Q̄ P = e^{iΦ} it reads (1 + cos Φ)/2.
- **Only the loop is seen** (`ab_gauge`, `ab_loop_gauge`, `ab_arms_pure_iff`). The detector's reading and the loop are
  gauge invariant, and both arms can be gauged to 1 at once, with their shared ends, exactly when the loop is 1.

So the flux is not on either arm, and nothing acts at a distance from it. It is the relation between the two arms'
records, which no single arm holds and which is seen only where they meet. Bell's correlation and the Aharonov–Bohm
phase are the same kind of fact: a relation readable only in a comparison.

This is the standard holonomy reading of the effect, in lattice gauge theory's terms; what is added is that it is the
same structure as the rotor meeting. Not modelled: why the loop's transport equals the enclosed flux (Stokes's theorem,
with plaquettes for the field), and the electron's own dynamics; the arms' transports are given.

## Simulation results

The relational rotor model reproduces the quantum correlation at every angle and reaches a CHSH score of 2.83; the best card model, with spinor half-boundaries chosen at the emitter, is a straight line that tops out at 2.

*Chart: The relational rotor model follows the cosine; card models follow a straight line (Monte Carlo simulation in chat · 400,000 to 1,000,000 pairs per angle)*

In the relational simulation the match probability was computed from the geometric product of the two setting vectors (rotor scalar part, squared); no cosine was typed in. Each detector’s own list averaged to zero, so each side alone looked random.

### Records compared, not settings (`tools/RotorBellBench.java`, 2026-12-20)

The bench runs the middle-drops-out picture with each step blind to what it should not see. A detector holds only its
own setting and the photon p it meets, and returns its record, ap or pb, in Cl(2,0) on the polarization plane (a
polarizer at φ is the unit vector at 2φ). The comparison holds only the two records: it multiplies them, forms the
rotor R = (1 + M)/|1 + M| from M = (ap)(pb), and draws “same” with probability ⟨R⟩₀². It never sees a, b or p.

- The middle drops out: (ap)(pb) equals ab to 5e-16 over 100,000 random draws, and p → −p changes it by exactly 0.
- The correlation is cos 2Δ at every angle from 0° to 90° (400,000 pairs per angle), and CHSH at 0°, 45° / 22.5°, 67.5°
  is 2.8282.
- Each list averages to zero, and Alice’s does not move as Bob’s setting goes from 0° to 90°.

Two models in which each detector writes its bit alone, from its own record, run beside it. Writing the sign of ⟨ap⟩₀
gives the straight line and CHSH 1.9985. Passing the photon by Malus’s law, with probability (1 + ⟨ap⟩₀)/2, gives
½ cos 2Δ, CHSH 1.4137, and 75% agreement at equal settings.

What the run shows and what it assumes. The comparison produces the cosine from the records alone, with no setting in
view: that is the cancellation working. The bits are written as the gauge reading says. Alice’s bit is the sign
convention σ, a fair coin, and Bob’s bit, read against hers, is σ times the joint fact. So Bob’s bit exists only once
the records are compared, and the randomness of each list is built in by the convention coin rather than found. The two
local models show what goes wrong if each record is turned into a bit before comparison: p no longer drops out, and
the score falls to 2 or below.

### A deterministic meeting (models D and E, 2026-12-20)

Model D reads Alice’s click from her own record, sign⟨ap⟩₂, and sets the joint fact at the meeting from both
records, “same” iff the photon’s phase u is below ⟨R⟩₀² (What a click is); Bob’s click is Alice’s times the joint
fact. Model E is the same read from Bob’s end. Nothing is drawn but the source.

- The correlation is cos 2Δ at every angle, CHSH 2.8313 (D) and 2.8276 (E), against 2√2 = 2.8284 (400,000 pairs per
  setting).
- Each list averages to zero, and neither moves as the far setting goes from 0° to 90°.
- Under p → −p, Alice’s click flips and the joint fact stays, in 100,000 of 100,000 random draws, and the joint fact
  read from either end is the same in 100,000 of 100,000.

### Three records, a deterministic meeting (`tools/GhzMeetBench.java`, 2026-12-20)

The meeting of “A deterministic meeting for three records”, with the source drawing t₁, t₂ uniform and the third
photon −(t₁ + t₂). Nothing else is drawn.

- The middle drops out of the three records to 4.6e-15.
- The joint distribution matches (1 + xyz cos(φa + φb + φc))/8 at eight settings, whichever pair of ends is read
  locally: largest cell error 0.0014 to 0.0021 with 400,000 triples per setting, and 0.0004 with 4,000,000, falling
  as one over the square root of the count.
- Every single list and pair of lists averages to zero (within 0.005), the triple to cos(φa + φb + φc), and C’s
  list and its pairing with A do not move as B’s setting turns.
- At Mermin’s settings none of 400,000 products is off, for each choice of local pair: M = ⟨XXX⟩ − ⟨XYY⟩ − ⟨YXY⟩ −
  ⟨YYX⟩ = 4. Three clicks each read from its own record, with no meeting, give M ≈ 0, against a local bound of 2.
- Flipping any two photons keeps the fact, the product xyz and the set click’s rule in 100,000 of 100,000 draws.

The rotor rule is computed as (1 + ⟨M⟩₀)/2 for the unit M: the rotor (1 + M)/|1 + M| is 0/0 at M = −1, which is
where Mermin’s XYY settings put it, and rounding there picks a direction at random. A first run that formed the rotor
directly missed 31,000 of 400,000 Mermin products for that reason.

### GHZ with settings out of the plane (`tools/GhzSphereBench.java`, 2026-12-20)

The meeting of “GHZ with settings out of the plane”. The source draws λ = ±1 and t₁, t₂ uniform, with the third
photon at −(t₁ + t₂). The target is computed from spinor amplitudes, not from the closed form; the two agree to
8.9e-16.

- **Records.** The meeting reads Re(w₁w₂w₃) from the records to 2.3e-15, and the axis products exactly, whatever the
  photons were.
- **Joint distribution.** It matches quantum mechanics at eight settings: in the plane, on the axis, Z Z X, and five
  generic. That holds whichever pair of ends is read locally. The largest cell error is 0.0010 to 0.0024 with 400,000
  triples per setting and 0.0004 to 0.0008 with 4,000,000, falling as one over the square root of the count. The
  largest cells, p = ½ on the axis, have a standard error of 0.0008 at 400,000.
- **Moments.** Every single list averages to zero. The pairs give zⱼzₖ and the triple Re(w₁w₂w₃), all within 0.004.
  C's set click and its pairing with A do not move as B's setting crosses the sphere.
- **Certainties.** None of 100,000 triples is off at each of: Mermin's four settings, ZZZ (all three equal), ZZX
  (x = y) and XZZ (y = z).
- **Plane reduction.** In the plane with λ = +1, all three clicks equal those of `GhzMeetBench` in 100,000 of
  100,000 draws.

### n records (`tools/GhzNBench.java`, 2026-12-20)

The meeting of “n records”, for n = 2 to 8. The target is computed from each outcome's spinor amplitudes on the state.

- **Records.** Quantum probabilities sum to 1 within 1.6e-15, and the meeting reads Re(w₁⋯wₙ) from the records to
  1.6e-15.
- **Joint distribution.** The distribution of all n clicks was tested at five random settings per n, with the set end
  chosen at random, and 400,000 samples each. Its total variation distance from quantum mechanics is 0.0014 (n = 2)
  to 0.0065 (n = 8, 256 cells). The sampling noise is 0.0013 to 0.0066, estimated from two independent quantum
  samples of the same size. The largest single cell error is 0.0017.
- **Mermin's polynomial.** Over 20,000 samples per term, the polynomial is exactly 2ⁿ⁻¹ for every n from 2 to 8,
  with no product off its certain value. Clicks each read alone, with no meeting, stay within the local bound
  2^⌊n/2⌋ (for example 6.9 against 16 at n = 8).
- **The axis.** With every setting on it, all n clicks agree in 100,000 of 100,000 samples for each n, half the time
  all +1.
- **One end, off the plane** (n = 4, end 4 set, 2,000,000 samples). Each local result correlates with the branch
  as zₖ (0.8252 against 0.8253, 0.4542 against 0.4536, −0.6655 against −0.6663). The set end correlates more weakly,
  0.4685 against z = 0.6216, because it reads the branch through the others. Given the branch, the local results are
  independent to 0.0003. Ends 2, 3 and 4, the set end among them, have the branch part's distribution to a total
  variation of 0.0005, against noise of about 0.0010.


### W states (`tools/WStateBench.java`, 2026-12-20)

The meeting of “W states”: the source draws one angle shared by all three, one end is read locally and two are set
together. The target is computed from spinor amplitudes.

- **The closed form.** It agrees with the amplitudes to 2.8e-16. A common turn of the photon leaves the distribution
  as read from the records (4.4e-16); unequal turns move it by up to 0.43, so they are not symmetries.
- **What the ends carry.** A pair reaches CHSH 1.83 in a random search (Horodecki's maximum 1.886). Mermin's sum
  reaches 3.046.
- **Two ends on the axis.** Two clicks read by Malus's law from the shared photon give P(−,−) from 0 to 0.33 as the
  frame phases vary, where quantum mechanics needs 0 for every pair of phases.
- **The meeting.** It matches quantum mechanics whichever end is local, with largest cell error 0.0013 to 0.0019 at
  400,000 samples over eight settings (all on the axis, all in the plane, six random). Mermin's sum in the meeting is
  3.0456 against the quantum 3.0459.
- **A pair with any hidden variables.** An LP for the critical visibility, checked on the singlet at CHSH's settings
  (0.70711), finds none below 1 for two or three settings per end: no Bell inequality broken there.

### More outcomes, either end local (`tools/MultiOutcomeBench.java`, 2026-12-20)

Alice measures with a balanced set of directions a_k and weights t_k, Bob with a polarizer. Model A reads Alice
locally (outcome k with probability t_k(1 + ⟨a_k p⟩₀)) and sets Bob at the meeting by f of the relation (a_k p)(p b).
Model B reads Bob locally by Malus and sets Alice at the meeting, outcome k with probability 2t_k f of her relation
to the direction Bob's result steers her to; for two outcomes this is f itself. Quantum mechanics is computed from
4×4 matrices, effects t_k(1 + a_k·σ) on Φ⁺. Four measurements: two outcomes, the trine, the family {M, M̄, −1} of
`born_of_steering` at 70°, and a random triangle; Bob at 0°, 22.5°, 45° and 80°; 400,000 samples per setting.

- **The rotor rule.** A and B each match quantum mechanics, and each other, with largest cell error 0.0003 to 0.0034,
  which is sampling noise. Bob's list in A is 0.4985 to 0.5015 whatever Alice measures, and Alice's list in B is t_k
  to 0.0021.
- **The rule linear in the angle.** With two outcomes A and B agree (largest gap 0.0013), so the two-outcome gauge
  cannot tell the rules apart. With three they part, up to 0.0326. Bob's list in A moves with Alice's choice: at
  Bob 0° it is 0.4993 when she measures two outcomes and 0.5560 when she measures the trine, which is a signal. In B
  the set end's probabilities do not add to 1: off by up to 0.1111 for the trine, the 1/9 that the correlations
  1, −1/3, −1/3 give. Both models are off quantum mechanics by 0.014 to 0.053.

What the run checks and what it does not. The rotor rule's agreement of A and B is what `born_of_local_list` and
`meet_quantum` say; the bench checks the reading and the meeting as coded against matrices that type in no formula.
It compares distributions, not pairs: unlike models D and E for two outcomes, A and B draw separately, and no
coupling under which they agree pair by pair is written down. Model B's rule for a set end with more than two
outcomes, 2t_k f, is the reading carried over, not derived.

### More outcomes, deterministic (`tools/MultiOutcomeBench.java`, part 3, 2026-12-20)

Nothing drawn but the source, as in models D and E. The source has one gauge-invariant number, the photon's angle
with p and −p identified; D and E spend the gauge-odd half on the local click, which is a convention, and the
invariant angle on the meeting's number.

- **Model T: the three-outcome end read at its own end.** Alice's outcome is read from her own record by its
  gauge-invariant angle, v = frac(arg(a₁p)/π): outcome k is the k-th arc of [0, 1), of length t_k. The meeting's
  number is the photon's phase within that arc, u = (v − start_k)/t_k, uniform whatever k, and Bob is "+" iff
  u < ⟨R⟩₀² of (a_k p)(p b). It matches quantum mechanics (largest cell error 0.0003 to 0.0016, three measurements,
  four Bob settings, 400,000 photons each), and its pair is unchanged by p → −p for every photon.
- **Model S: Bob read at his end, the three-outcome result set at the meeting**, the analogue of E. Bob's click is
  sign⟨pb⟩₂, and Alice's outcome is drawn by the weights 2t_k⟨R_k⟩₀² at the photon's phase as both records hold it.
  It also matches quantum mechanics (0.0002 to 0.0017), but its pair changes under p → −p for every photon: Bob's
  click flips with the gauge, as in E, and a three-outcome result has no partner to flip with it. T and S give the same
  pair for only 12% to 43% of photons.
- **Model U: Bob read at his end by his record's gauge-invariant angle**, v = frac(arg(pb)/π), "+" on the first half;
  Alice's outcome set at the meeting by the weights 2t_k⟨R_k⟩₀² at the phase within Bob's half. It matches quantum
  mechanics (0.0003 to 0.0014), its pair is unchanged by p → −p for every photon, and its weights add to 1 to 7e-16.
  With the rule linear in the angle they miss 1 by up to 1/9.

So S fails only because it reads Bob by the gauge-odd sign. Read by the invariant angle, either end can be the local
one for three outcomes too, and the pair stays gauge invariant (an earlier entry here said the opposite, from model S
alone). What is different from two outcomes is pair by pair: T and U give the same pair for 0% to 55% of photons, while
D and E agree on the fact for every photon. For two outcomes the difference sits in the conventions; for three the
whole pair is invariant and nothing absorbs it. Whether some choice of local readings makes them agree is open: an LP
search found no Bell violation with only trines at Alice, against polarizers or trines at Bob (critical visibility 1
at best, two and three settings per end), so a local model is not ruled out there. The arcs are a choice: any local
rule giving outcome k a fraction t_k and leaving the phase within it uniform does the same.

### A contextual reading and the coin (`tools/MultiOutcomeBench.java`, part 5, 2026-12-20)

The reading R_k = t_k(1 + ⟨a_k p⟩₀) + ¼ t_k Re((a_k² − Q) p̄²), Q = Σ t_l a_l² (the same as `ctxReading`), was tried
on the trine, the two-outcome measurement, the {M, conj M, −1} family, 2000 random triangles and 500 coins between
random triangles, at 400 photons each:

- It adds to 1 to 7e-16. Its smallest probability is 1e-6, never negative (proved, `ctx_nonneg`). On every polarizer it
  differs from the rotor rule by at most 2e-16.
- Splitting a trine outcome into two halves and adding them back changes nothing (0).
- A coin choosing the trine or a polarizer reads up to 0.031 away from the chosen device's reading halved. The outcome
  (¼, polarizer 0) reads 0.031 apart on {coin: trine | polarizer} and on {coin: polarizer | polarizer}. The coin
  between two polarizers keeps it exactly.

An earlier run weighted the extra term by (1 − |Q|²)/32 and found 0.003; the constant ¼ is proved nonnegative.

## What is proved
 (`CliffordMachine/Rotors.lean`, 2026-12-20)

221 theorems,

 using only Lean’s standard axioms. Names in `code` are theorems in
[`Rotors.lean`](../Rotors.lean).

**In any Clifford algebra**, over any ring and quadratic form:

- The middle drops out, (ap)(pb) = ab, for every p of unit square (`middle_drops`). In general p leaves its square as
  a scalar (`middle_scales`): a null p kills the relation (`middle_null`), and p² = −1 flips it (`middle_neg_one`).
- Only relative sign exists: p → −p flips both records and leaves their product (`gauge_alice`, `gauge_bob`,
  `gauge_compare`).
- Bob’s record pb is the reverse of bp (`bob_reverse`).

**On the polarization plane** (vectors as complex numbers, uv = conj(u)·v, a polarizer at α the unit vector at 2α):

- The comparison is the same whichever photon was emitted, and turning the whole setup leaves it (`compare`,
  `compare_indep`, `gp_rotate`).
- Each record alone averages to zero over any source that emits p and −p equally (`alice_mean_zero`,
  `bob_mean_zero`), and over a rotation-symmetric source Alice’s record is distributed exactly as the photon is,
  whatever her setting (`alice_uniform`).
- The rotor R = (1 + M)/|1 + M| has ⟨R⟩₀² = (1 + ⟨M⟩₀)/2 and ⟨R⟩₂² = (1 − ⟨M⟩₀)/2, adding to 1 (`pSame_eq`,
  `pDiff_eq`, `pSame_add_pDiff`). For polarizers this is Malus’s law, cos²(α − β), whatever photon was emitted
  (`malus`), and the correlation is cos 2(α − β) (`corr_pol`).
- The two halves of the meeting: R R = M (`rotor_sq`). Each side supplying R makes the whole relation, and the
  probability is the half’s scalar part, squared.
- Angle doubling is squaring: a polarizer is the square of its half-angle rotor (`pol_eq_sq`), and Malus’s law is the
  half-angle relation’s scalar part, squared (`malus_half`).

**The bounds:**

- CHSH reaches 2√2 at 0°, 45° / 22.5°, 67.5° (`chsh_pol`) and never more, for any four settings (`chsh_le`,
  `chsh_ge`).
- Any model in which each side’s result, or its mean, is a function of its own setting and a shared variable, averaged
  over any distribution, has |S| ≤ 2 (`local_chsh_le`), so no such model gives the relational correlation
  (`no_local_rel`). Writing the sign of one’s own record is such a model, and that sign is not gauge invariant
  (`sign_gauge`).
- Malus’s law applied at each detector alone gives half strength, ½ cos 2(α − β) (`malus_local_corr`), and 3/4
  agreement at equal settings (`malus_local_agree`).
- Three settings at each end, 0°, 60° and 120°: a local model whose equal settings always agree has its three pairs of
  different settings correlate at least −1 in sum (`local_three_ge`), so it agrees at least a third of the time
  (`local_three_agree`). The relation correlates −1/2 at each pair (`trio_corr`) and agrees a quarter of the time
  (`trio_agree`), so no local model gives it (`no_local_three`).

**Against quantum mechanics:**

- The relational joint distribution is (1 + xy cos 2(α − β))/4 (`relJoint_eq`). Its marginals are 1/2 whatever either
  setting (`relJoint_marg_left`, `relJoint_marg_right`), flipping both results leaves it (`relJoint_flip`), equal
  settings agree on every axis (`relJoint_equal`), and turning the setup leaves it (`relJoint_rotate`).
- It equals the quantum prediction for two photons in (|HH⟩ + |VV⟩)/√2 (`relJoint_eq_quantum`).

**Three records (GHZ).** The source emits three photons whose product is 1, (p, q, (pq)⁻¹), from a finite group of
rotations; each record is the setting rotor times its own photon, and the comparison multiplies the three.

- The middle drops out of all three, leaving the product of the settings (`ghz_compare`).
- Each record alone and each pair average to zero (`ghz_single_zero`, `ghz_pair_ab_zero`, `ghz_pair_ac_zero`): only
  the three together carry a relation.
- “Product +1” has probability (1 + cos(φa + φb + φc))/2 (`ghz_prob`), the angles adding, which is the quantum value
  for (|000⟩ + |111⟩)/√2 with settings in a plane (`ghz_quantum`).
- At Mermin’s settings every product is certain, +1 for XXX and −1 for XYY, YXY, YYX (`ghz_mermin`), and no
  assignment of local ±1 values gives all four (`mermin_local`).

**A deterministic meeting for three records.** Two clicks are read alone, x = sign⟨A⟩₂ and y = sign⟨B⟩₂; the fact is
u < ⟨R⟩₀² with u read from the doubled phases of A and B; the third click is x·y times the fact.

- Flipping any two photons keeps the fact (`ghzFact_ab`, `ghzFact_ac`, `ghzFact_bc`), and the set click follows the
  third record (`ghzZ_ab`, `ghzZ_ac`, `ghzZ_bc`).
- The three clicks multiply to the fact (`ghzMeet_product`).
- Mermin’s settings make the fact hold (XXX) or fail (XYY, YXY, YYX) for every emission (`ghzMeet_mermin`).
- Over a finite source closed under a half turn of each photon, any two of the three clicks read alone are even given
  the fact: either sign can be flipped without changing the weight of any fact (`ghzMeet_even_ab`, `ghzMeet_even_ac`,
  `ghzMeet_even_bc`, from `even_split`).

**GHZ with settings out of the plane.** A setting is a Bloch direction (w, z).

- **Quantum mechanics.** For (|000⟩ + |111⟩)/√2 it gives (1 + Σ xⱼxₖ zⱼzₖ + x₁x₂x₃ Re(w₁w₂w₃))/8
  (`ghz_sphere_quantum`). On the axis the three results agree (`sph_axis_agree`).
- **The photons.** Rotations about the axis whose product is 1, and the half turn of all three, leave the state as it
  is (`ghz_phase_symm`, `ghz_flip_symm`).
- **The records.** The meeting reads the whole distribution from the records, the photons dropping out (`sph_compare`,
  `sph_axis_compare`, `sph_records`).
- **Local clicks.** Malus's law against each record's own axis part, with the half turn shared, gives the quantum
  pair distribution (`sph_pair_local`, `sph_pair_quantum`).
- **The meeting.** The local pair times the meeting's rule for the product is the quantum joint (`sph_meeting`). The
  rule is the rotor rule against the steered direction, which is a unit vector, so the rule is a probability
  (`sph_steer_unit`, `sph_fact_eq`, `sph_fact_bound`). In the plane it is the plane meeting (`sph_plane`).

**n records.** GHZ on n records with settings anywhere:

- **Quantum mechanics.** It is read on the state's two corners (`nQuantum`). For three records it is the earlier
  formula (`nQuantum_three`), and splitting off the last record gives `nJoint` (`nQuantum_snoc`).
- **The records.** The photons drop out of the plane product, and the half turn leaves the distribution (`n_compare`,
  `n_records`).
- **Local ends.** Malus's law against each record's own axis part, with the half turn shared, gives the quantum
  distribution of any n of n + 1 ends (`n_local`).
- **The meeting.** The local distribution times the meeting's rule is the quantum joint (`n_meeting`). The rule is the
  rotor rule against a unit vector, so a probability (`n_steer_unit`, `n_fact_bound`). In the plane it is the rotor
  rule of the comparison (`n_plane`).
- **Mermin.** On local values Mermin's polynomial is Re ∏(aₖ + bₖ i) and so at most 2^(n/2) (`mermin_n_expand`,
  `mermin_n_local`).

**A result at one end.**

- **Two parts.** The statistics are the branch part plus the plane relation of all the ends (`nQuantum_parts`).
- **Only all the ends see the plane relation.** Dropping any one end leaves the branch part (`n_drop_any`).
- **Gauge.** Flipping two results leaves the plane relation (`corner_flip`), so in the plane every pair of results is
  a gauge (`n_flip_plane`). Off the plane a single result's sign is physical (`sph_flip_one`).
- **The set end.** The meeting's rule is Malus's law at the set end averaged over the branch's posterior given the
  local results, plus the plane relation (`n_posterior`, `n_fact_posterior`).

**W states.**

- **Quantum mechanics.** `w_quantum` gives the prediction. Each end alone is Malus's law at a third of the strength
  (`w_single`), and a pair carries (2/3) Re(wⱼw̄ₖ) − zⱼzₖ/3 (`w_pair`).
- **Symmetries.** A common rotation leaves W (`w_phase_symm`), and among diagonal local operations only a common one
  does (`w_diag_symm`).
- **The records.** The common photon drops out of each pair, and the meeting reads the distribution from the records
  (`w_compare`, `w_records`).
- **Locality.** On the axis two ends are never both − (`w_poles`), so no two ends can be read locally from a shared
  photon (`w_two_local_impossible`). The meeting's draw for the other two is a distribution (`w_cond_sum`).

**In space (spin-1/2).**
 Vectors as pure quaternions, uv = −(u·v as quaternions), so settings may point anywhere:

- The middle drops out (`compare3`), the probability is (1 + a·b)/2 = cos²(θ/2) for Bloch directions θ apart
  (`pSame3_compare`, `born3`), and CHSH stays at most 2√2 (`chsh3_le`).

**The rule is forced.** Any probability that depends on the relation alone, reads a mixture of relations as the same
mixture, is unchanged by swapping the two ends, swaps “same” and “different” when one polarizer turns 90°, and makes
equal settings agree, is (1 + ⟨M⟩₀)/2 (`born_of_mixture`, `born_forced`; the symmetries are `gp_swap` and
`gp_neg_right`).

**Without assuming linearity.** Alice's unread measurement leaves Bob the relation of her weighted directions
(`steer_sum`), zero exactly when they are balanced (`steer_unread`). Any probability of unit relations alone that
reads every balanced ensemble as 1/2 on average, is unchanged by swapping the ends and makes equal settings agree is
(1 + ⟨M⟩₀)/2, with no continuity assumed and nothing asked of non-unit relations (`born_of_steering`,
`born_steered`); the rotor rule reads every balanced ensemble as 1/2 (`rotor_balanced`).

**Measurements with more outcomes.** The local reading t_k(1 + ⟨a_k p⟩₀) (`reading`) is never negative
(`reading_nonneg`), adds to 1 for every photon exactly when the measurement is balanced (`reading_total_iff`), and
over a source emitting p and −p equally gives outcome k a fraction t_k of the time (`reading_mean`). With Alice local
and Bob set by f of the steered relation, Bob's list is Σ t_k f(a_k b) (`meetJoint`, `meet_source`, `meet_bob`);
with Bob local it is 1/2 (`bob_local`); if the two agree for every balanced measurement, f is the rotor rule
(`born_of_local_list`). With the rotor rule the joint distribution is the quantum one for effects t_k(1 + a_k·σ) on Φ⁺
(`meet_quantum`), which add to the identity exactly when the measurement is balanced (`effect_sum`).

**Not proved in Lean.** That the two-record deterministic meeting reproduces the distribution is checked by the
bench, not proved. For three records the structure is proved (gauge, product, Mermin, evenness), but that the
meeting’s number is uniform over a continuous source, which turns the evenness into the quantum distribution, is
checked by the bench only. The same holds off the plane: the algebra of the meeting is proved, and the uniformity of
the local residuals and of the meeting's number over a continuous source is checked by the bench, for three
records and for n.

## Qubits run on the same mechanism

A qubit is a spinor, so it is a relative value with no absolute reference point. Its global phase cannot be observed; only the relative phase between its components, and its orientation relative to a measurement basis, have physical meaning.

Gates are rotors. The probability of a measurement outcome is cos²(θ/2), where θ is the angle between the qubit’s Bloch direction and the measurement axis: the same squared scalar part as in a Bell test. An entangled register is a relation across qubits, read against the measurement settings, exactly as with photon pairs.

## Open questions

Answered in this document:

- Where rotors come from: a distinction has no absolute value, so it is a difference, a vector; the product of two differences is a rotor (Why distinctions are directional).
- Why probability is squared: a measurement is a two-sided meeting, with the sensor and the photon each supplying half the angle (Why the square: a two-sided meeting).
- The reading step: the detector reads the fixed emitted relation as one half of that meeting, and the photon supplies the other half.
- Angle doubling: projecting the spinor onto the unit circle is the squaring map z → z², which doubles angles; it is the same squaring as the Born rule (Photons as rotors, pairs as one relation).
- Why each list is random and the comparison exact: the photon meets itself, (ap)(pb) = a(pp)b = ab, and a single side’s sign is a gauge (The middle drops out).
- Three or more entangled particles (GHZ): with three records whose photons multiply to 1, the middle drops out of
  all three, every single record and pair is random, the angles add as quantum mechanics requires, and Mermin’s
  products come out certain (What is proved). Settings in a plane here; out of it below.
- The two-sided meeting, in part: the rotor squares back to the relation, R R = M, so two halves make the whole
  (What is proved).
- What a click is: the reading of the relation from one end. One click per pair may be a local fact, and reading it
  fixes the gauge; the other end’s click is its relation to the first, set when the records meet (What a click is).
- Where the probability comes from: it is forced by consistency under mixing and the setup’s symmetries
  (`born_of_mixture`), and the one joint result can be produced deterministically from the two records
  (What a click is).
- A deterministic meeting with three records (GHZ): two clicks are read locally, the fact is set by comparing, and
  the third click follows; Mermin’s products are certain for every emission, and the quantum distribution follows
  from the gauge (A deterministic meeting for three records).
- GHZ with settings out of the plane: the pairs correlate along the axis, the photons are the state's symmetries, two
  clicks are Malus's law against their own records, and the product is set by the rotor rule against the steered
  direction (GHZ with settings out of the plane).
- n records: all ends but one are local and the last is set by the same rotor rule, and Mermin's polynomial reaches
  2ⁿ⁻¹ against at most 2^(n/2) for local values (n records).
- W states: their relations are of pairs and their symmetries only a common rotation, so one end is local and two
  are set at the meeting. The cost is fixed by what the state's symmetries can carry (W states).
- What a result at one end is, off the plane: a local fact, its reading of the shared branch, plus a share of a
  relation of all the ends that no proper set of ends sees and whose sign at one end is a gauge (A result at one end,
  off the plane).
- Consistency when a relation is split into finer pieces, in the form of mixtures: a relation given as a mixture is
  read as the mixture, and this forces the rule.
- Why the meeting reads mixtures linearly: it need not be assumed. A measurement with any number of outcomes is
  Malus's law against each direction, weighted; it is a probability exactly when the measurement is balanced
  (`reading_total_iff`), which is also when its effects add to the identity (`effect_sum`). Asking Bob's list to be
  one his own record could give forces the rotor rule on unit relations, with no linearity, no non-unit relations and
  no continuity (`born_of_local_list`, through `born_of_steering`). What remains is below.
- A deterministic three-outcome meeting, from either end: each local end read by its record's gauge-invariant
  angle, the set end by the phase within the local arc. Both match quantum mechanics and are gauge invariant pair by
  pair; reading Bob by the gauge-odd sign instead is not (More outcomes, deterministic).
- What makes Bob's list local when Alice measures three outcomes: a reading of one photon must add to 1 whatever the
  photon, which forces Malus's law (`born_of_local_total`), and a set end reads the steered relation by the same rule,
  since the middle drops out. Then Bob's list does not depend on Alice's choice (`no_signal_of_local_total`).
- Why the set end reads by the photon rule: it must give some outcome for every direction it can be steered to, which
  is every unit vector, so its rule meets the same totality as a photon reading, and that has one solution
  (`total_reading_unique`, `no_signal_of_set_total`).
- Whether the algebra gives noncontextuality: it does not. A reading built from its operations can see the rest of
  the list through Q = Σ t_l a_l² and still be total, nonnegative and the rotor rule on polarizers (bench, part 5).
  A coin choosing between devices does give it, with a device read as its list (`noncontextual`, `reading_form`,
  `born_of_mixing`).
- Why a device is its list, in part: label-blindness is the meeting principle, since records carry no labels
  (`labelBlind_of_records`). Consistency with coins is not, and it is what picks the rotor rule among readings from
  records (`ctx_not_mix`, `rotor_mix`). It only matters for devices that are not coins of polarizers, such as the
  trine (`trine_not_polarCoin`, `polarCoin_total`).
- Consistency with coins for devices beyond polarizers: with polarization and path together, detectors that read
  their own amplitude read the square (`path_born`), a detector reads its list entry alone (`path_noncontextual`), a
  coin is a beam splitter (`path_coin`), and the trine is a device on one extra path (`trine_path_reading`)
  (Polarization and path together).
- The path model's own Bell pair: an amplitude is the scalar part of a record (`amp_row`), the pair's amplitude is the
  scalar part of the compared records, and the middle drops out with paths (`pair_middle`); the pair reads the plane's
  meeting with both ends noncontextual and no signalling (`pair_meet`, `pair_marginal`). Two photons at a beam
  splitter give Hong–Ou–Mandel, the dip set by the photons' own relation (`hom_balanced`) (Two photons, each with
  paths).
- The delayed-choice eraser: the pair is the Bell pair on paths (`eraser_pair`), the signal alone is flat whatever the
  idler meets (`eraser_signal`), and the fringe appears only in the comparison with the idler's records
  (`eraser_sorted`, `eraser_which_path`, `eraser_fringe`). No time order enters (The delayed-choice eraser).
- The rule for complex amplitudes: the real path rule and the phase gauge give |z|², with no totality on complex
  states assumed (`complex_born`, `eraser_born`) (The complex rule).
- Phase as real modes: with two real modes per path a complex amplitude is two real ones and a phase is a rotation of
  the path's plane; a detector on a path reads |z|² by the real rule alone, and blindness to phase follows
  (`amp_two_modes`, `orthogonal_two_modes`, `two_modes_born`, `two_modes_phase`) (Phase as real modes).
- Aharonov–Bohm: the potential as link relations whose site references cancel in the middle; each arm alone is pure
  gauge, and the fringe is the rotor rule of the loop, seen only where the arms meet (`transport_regauge`,
  `open_pure_gauge`, `ab_fringe`, `ab_arms_pure_iff`) (Aharonov–Bohm: the loop is the comparison).

Still open:

- Locality of detectors, in full. A detector's amplitude is the scalar part of its record (`amp_row`), but that a
  detector reads only its own amplitude, and that amplitudes reaching one record add before the square, are still
  taken, not derived from the meeting principle.
- The swap sign. Two photons at a beam splitter need the sign with which two unlabelled histories add; photons take
  s = 1, and nothing here fixes it.
- The pair as given. The pair state is (|HH⟩ + |VV⟩)/√2 on polarization, or (|A a⟩ + |B b⟩)/√2 on paths for the
  eraser; no source that emits it is written down.
- Flux from field. In the Aharonov–Bohm model the loop's transport is given; that it is the enclosed flux needs
  plaquettes and Stokes's theorem, not written down.
- A path's plane. A path carries two real modes, so its phase is a rotation of real modes (`two_modes_born`), but why
  a path has a plane, as the photon's polarization does, is not derived. And a detector on a path is taken to click
  for either of its modes, which is a merge of two real detectors, not a new kind of detector.
- Naimark's completion in Lean. That every balanced list has a device (`frame_iff_balanced` gives the condition) is
  the standard theorem, not formalized here.
- Agreement pair by pair for three outcomes. T and U agree in distribution, not pair by pair; whether any choice of
  local readings makes them agree, as D and E agree on the fact, is open.
- A natural local reading for three outcomes. The arcs of model T work, and so does any rule that gives outcome k a
  fraction t_k and leaves the phase within it uniform; none is singled out, unlike the sign of the record for two.
- Whether W's two-particle state has a local model for all measurements. That would let two ends be local, with
  hidden variables beyond W's symmetries. Also general states, where the symmetries may be fewer still.
- A meeting number symmetric in the records. The one used sums the local ends' residuals, so it names which end is
  set; any such choice gives the same statistics, but no symmetric one with a uniform distribution is written down.
- Whether any experiment could tell the deterministic meeting from other readings with the same statistics. None is
  known: every reading in this family predicts the same numbers.
- Why exactly the all-ends relation waits for the comparison, and nothing else. Off the plane a click is part local
  fact; that every proper set of ends sees only the branch part is proved (`n_drop_any`), but not derived from the
  null instant of emission (The meeting is the comparison).
