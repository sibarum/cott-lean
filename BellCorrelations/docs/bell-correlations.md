# Bell Correlations as Macro Entanglement

> **Superseded (2026-12-20).** This note is kept as history. The working theory is now
> [Clifford machines: distinction, rotors and Bell correlations](../../CliffordMachine/docs/rotors-and-bell.md), which
> starts fresh and takes none of the assumptions below.

A working note that maps my intuition about Bell correlations onto standard physics terminology. It marks clearly which parts are established physics and which parts are my interpretation. Names in `code` are theorems in [`Bell.lean`](../Bell.lean).

---

## 1. The claim in one paragraph

Bell correlations are **macro entanglement**: the correlation is a property of the whole experimental setup (source, both detectors, both setting choices), not of the particles alone. The source creates a **probability bond** between two outcomes. It fixes a *relation*, not answers: each outcome on its own is a fair coin flip, and neither is decided in advance. The bond sets only how often the two outcomes match, and the angle between the two settings decides whether it shows up as matching, opposite, or nothing at all. It lasts until something disturbs it, however far apart the ends are and whatever carries them, and a full-strength bond has room for only one partner. No signal is sent and nothing travels backward. Each side's setting choice is free. Because the bond never fixes either end, only the relation between them, it can't be used to send a message. Bell's theorem says every model has to give something up. This one keeps free choice and no backward influence. What it gives up is the idea that each end has its own complete, separate state (*nonseparability*). Seen from inside, each measurement has one result; whether the other results also occur is left open.

---

## 2. Vocabulary map

| My term / image | Standard term | Notes |
|---|---|---|
| Macro entanglement | Entanglement as a property of the joint system; nonseparability; correlations in the joint statistics | The correlation is only visible when both sides' records are compared. |
| Photons don't experience time | The spacetime interval (proper time) along a null path is zero | Say it this way. "A photon's experience" is undefined because a photon has no rest frame. |
| Probability bond | Entanglement (at full strength, a maximally entangled pair) | It joins the odds, not the objects. The correlation function E(a, b) is how the bond shows up at a given pair of settings. |
| Nothing disturbed it | Coherence; its loss is decoherence, the environment interacting with one half and picking up information about it | What the bond's survival depends on, rather than time or distance as such. |
| The pinch | Zero-interval connection between emission and absorption events | One case of an undisturbed bond: light in flight. *Not* a backward signal, and not the reason the bond holds (Section 6, question 1). |
| Two threads meeting at the source | The "zigzag" (Costa de Beauregard): detector A → source → detector B | Both legs are null paths for photons. |
| Spacetime crochet | Retrocausal / time-symmetric interpretations (broad family) | Mine differs: no backward-propagating influence, only a bond that spans both ends. |
| Striking a hole | Measurement event; the interaction that records an outcome | A matter of degree, with no threshold (Section 6, question 4). |
| The stitch attaches to whatever requires the information | Relational quantum mechanics (Rovelli); the absorber's role in the transactional interpretation (Cramer) | The detector is an active participant. |
| Abelian field carrying non-abelian information | The EM field is a U(1) (abelian) gauge field; polarization measurements in different bases don't commute (SU(2)-type structure) | The non-commuting part is what lets S pass 2 (`chsh_sq`). The cosine shape comes from linearity in the settings (`cosine_of_linear`). |
| Alignment of reality, not transfer of information | No-signaling theorem; nonlocal correlation without communication | The alignment belongs to the joint history, not to Bob's local state. |
| Free choice of setting | Measurement independence / "freedom of choice" assumption | My model keeps choices free (unlike superdeterminism). |
| Wavefunction more centralized for larger amounts | Shorter de Broglie wavelength; decoherence from coupling to the environment | |

---

## 3. Established physics (not in dispute)

### 3.1 The singlet state and symmetry
- Spin-0 (singlet) state: total angular momentum 0, the same under any rotation.
- Same-axis measurements: perfect anticorrelation (conservation of angular momentum).
- Correlation depends only on the angle θ between the settings: E = -cos(θ) for spin-1/2.
- For polarization-entangled photons: E = cos(2θ). Same angle → always agree; 90° → always disagree; 45° → no correlation.

### 3.2 Bell's theorem
- A local model is one in which each side's result comes from preset answers, or from a random roll using a hidden bonus that both sides carry a copy of. The simplest gives the straight line -1 + 2θ/π for spin, and none gives the cosine (`no_local_cosine` in `CliffordMachine/Kuramoto.lean`).
- So "the answers are not predetermined" is not enough to escape Bell. The randomness has to belong to the pair: the chance of outcomes x, y = ±1 is (1 + x·y·E)/4, where E touches only the product x·y (`joint`, `singlet_joint`).
- CHSH bound: local models give S ≤ 2. Quantum mechanics allows up to 2√2 ≈ 2.83 (Tsirelson bound).
- Conservation and rotational symmetry explain the *shape* of the correlation but not the violation. A local model with the same symmetry still can't reach the cosine.

### 3.3 No-signaling
- Bob's results on their own are always 50/50, whatever Alice's setting is.
- This is a measurable condition (local statistics don't depend on the distant setting), confirmed in experiments.
- Any model with a link between the two sides has to reproduce it. A link that affects only how often two fair outcomes match does this automatically (`no_signal_left`, `no_signal_right`).
- That alone doesn't single out quantum mechanics: such a link could reach S = 4 (`box_chsh`).

### 3.4 Independence of choices
- Setting sequences from the two sides are recorded and come out statistically independent.
- The correlation is in the *outcomes*, conditioned on the *pair* of settings, never in the settings themselves.

### 3.5 Each half is random, the whole is exact
- One half of a singlet, looked at alone, is completely random in every direction (`half_left`, `half_right`). It can't be told apart from a spin at infinite temperature.
- The pair together is one exactly specified state, with zero entropy. Classically a whole can't have less entropy than one of its parts. Here it can, because the information is in the relation and in neither part.

### 3.6 Monogamy
- If two particles are maximally entangled with each other, neither can be entangled with a third, and weaker entanglement is shared out under a fixed limit (Coffman, Kundu, Wootters 2000).
- The Bell test has a limit of the same kind: for three spins, S² for one pair plus S² for another pair sharing a spin is at most 8 (Toner and Verstraete 2006). One case is proved here: the singlet and a record of one half (`budget_le`).
- A hidden bonus has no such limit, because it could be copied to any number of partners. This is why the bond belongs to the pair and isn't information each side carries a copy of.

### 3.7 Gravity along the path
- "The angle between the settings" assumes both labs agree on directions. In curved spacetime two distant directions can be compared only by carrying one along a path to the other, and the path can turn it.
- If one half is turned by g on its way and the other by h, in the plane of the settings, the correlation is -cos(a - b - (g - h)) (`carried_corr`). Only the difference of the two turns matters (`carried_eq`).
- The bond is intact: turning one setting by the same amount gives the flat correlation back (`carried_realign`). Gravity changes which settings count as the same, not the strength of the bond.
- Neither side can see this alone (`carried_left`, `carried_right`). It shows only when the records are compared (`carried_flat_iff`).
- The proofs take the turns g and h as given. Getting them from an actual gravitational field, including the turn caused by the particle's own motion, is the calculation of Terashima and Ueda (2004).
- So the bond is not a force and not a kind of gravity. Gravity shapes the paths; the bond relates the spin directions at their ends.

### 3.8 Entanglement swapping
- Take two separate singlets and measure one half of each together. The two outer halves never met, yet each of the four possible outcomes leaves them fully entangled (`swapped_corr`, `swapped_chsh`).
- The outcome says which correlation they have: -cos(a - b), cos(a - b), cos(a + b) or -cos(a + b). Someone told the outcome can change one setting to match and get the singlet's correlation back (`swapped_fix`).
- Without the outcome, the outer halves look completely random together, not just one at a time (`swapped_unknown`). So the joint measurement can't be used to send a signal.

---

## 4. Key experiments

| Experiment | What was entangled | How settings were chosen | Relevance |
|---|---|---|---|
| Delft, Hensen et al. 2015 | Electron spins in diamond, ~1.3 km apart | Fast random number generators | Loophole-free test; S ≈ 2.42. Entanglement set up via photons (entanglement swapping). |
| NIST, Shalm et al. 2015; Vienna, Giustina et al. 2015 | Photons | Physical RNGs (NIST mixed in pseudorandom bits from movies, digits of pi, etc.) | Loophole-free photon tests. |
| BIG Bell Test, 2016 (published 2018) | Various (photons, atoms, superconducting qubits) | ~100,000 human volunteers | Human choice gives the same violation. |
| Cosmic Bell, Handsteiner 2017; Rauch 2018 | Photons | Color of light from Milky Way stars, then distant quasars | Any hidden link between choice and source would have to be billions of years old. |
| ETH Zurich, Storz et al. 2023 | Superconducting qubits (collective states of many electrons), ~30 m apart | Fast RNGs | Loophole-free test with macroscopic circuits; linked by microwave photons. |
| Caltech, de Riedmatten et al. 2006 | Photon + stored atomic excitation | — | Bell violation preserved after up to 21 µs of storage in an atomic memory. |
| Geneva, Clausen et al. 2011 | Photon stored in a rare-earth-doped crystal | — | CHSH violation after storage and release; S = 2.64 ± 0.23. |
| Liu et al. 2021 | Two remote quantum memories | — | Entanglement between two memories 3.5 m apart, 80.4 ± 2.2% fidelity after retrieving both halves. S = 2.43 ± 0.13 was measured on the photon pairs *before* storage, so this is not a Bell violation after storage. |

**Pattern:** the same quantum correlation appears whether the system is photons, electrons, atoms or macroscopic circuits, and whatever makes the choice (RNG, human, quasar). It is reduced only by experimental imperfection, never by mass or by the type of chooser.

---

## 5. Where my model sits among interpretations

| Interpretation | Core idea | Overlap with mine | Difference |
|---|---|---|---|
| Zigzag (Costa de Beauregard, 1950s) | Correlation runs A → source → B through spacetime | Same geometry | Usually framed as backward causation; mine is a bond carried along the path, with nothing sent either way. |
| Transactional (Cramer, 1986) | Offer wave forward, confirmation wave backward; the event is the handshake | Detector is an active participant | Mine has no backward-moving waves. |
| Retrocausal (Price, Wharton) | Future settings constrain past hidden states | No faster-than-light signal | In mine the source fixes the relation and the settings only decide how it shows up, so they never shape the origin. |
| Relational QM (Rovelli) | Properties are definite only relative to an interacting system | "The stitch attaches to whatever requires the information" | Rovelli doesn't use spacetime-interval geometry. |
| Superdeterminism | Choices and source were correlated in the distant past | — | Mine keeps choices free and independent. |
| Many-worlds / decoherence views | Entanglement spreads into the apparatus; consistency appears when records meet | Macro entanglement; alignment of the joint history | Compatible. "A single aligned reality" describes the view from inside, not a claim that the other outcomes don't occur (Section 6, question 6). |

---

## 6. Questions in my model

### Answered

The answers to 1, 2, 4 and 5 are my interpretation. The mathematics behind 1, 3 and 4 is proved, and so is the swapping in 2.

1. **Timed segments.** *Bell violation survives when a photon is stored as a matter excitation (real proper time, microseconds or more). Does the pinch depend on zero interval?* No. A stored photon is an undisturbed bond, the same as one in flight. Zero interval couldn't be the reason in any case: any two events share an event at zero interval from both (`null_bridge`), so a link that held across every zero interval and composed would link everything to everything (`pinch_total`).
2. **Matter experiments.** *In Delft and ETH each particle sits in its lab with nonzero proper time before measurement.* The same answer: the bond lasts until disturbed, whatever carries it. Delft adds something. Its two electrons never shared a source; they are linked by a joint measurement on their photons. The path runs from one electron through both sources and the junction to the other, as the map ψ · J · ψ, where J is the junction's outcome (`swapped_eq`, `swapped_path`). In principle every outcome makes a full-strength bond, and the outcome says which one (`swapped_corr`). The 2015 Delft paper reports one of them, the singlet. A second run also used another, which its detectors could tell apart from the first, and found a violation with the two kinds combined (Hensen et al. 2016). Without knowing the outcome there is no correlation at all (`swapped_unknown_corr`). So a connected path isn't enough, and what happens at each junction is part of the bond.
3. **Where the cosine comes from** (previously question 4). Treat the bond as a map ψ carried from one side, through the source, to the other:
   - Passing through the source flips the spin: ψᵀ · spin(a) · ψ = -spin(a) (`bond_flip`).
   - The correlation is half the trace of the closed path (`mean_path`), which is -cos(a - b) (`singlet_corr`).
   - The two settings multiply to a scalar cos(a - b) and a bivector of size sin(a - b) (`spin_mul`). The trace keeps the scalar. The bivector it drops is exactly the part that doesn't commute (`spin_comm`).
   - The dropped part sets the size of the violation: in the singlet the mean of S² is 4 - 4 sin(a - a') sin(b - b') (`singlet_chsh_sq`), which is at most 8, the square of 2√2.
   - Why not the straight line: a correlation that is linear in each setting direction, is -1 at equal settings and never exceeds 1 in size has to be the cosine (`cosine_of_linear`), and the straight line isn't linear in that sense (`line_not_linear`).

   These are proved for spin-1/2. For polarization the same calculation runs with doubled angles and a source that doesn't flip, giving cos(2θ). It is standard quantum mechanics written along the path, so it makes the picture precise but doesn't favor it over other interpretations.

4. **What strikes a hole?** *How big does a disturbance have to be to count as a measurement?* There is no threshold. A measurement is the same thing as any other disturbance, only more complete: something interacts with one half and carries off a record of it, and the bond weakens as the record gets fuller. One atom absorbing the photon and a permanent record in a lab differ in degree, not in kind.
   - The mathematics agrees for a record of one half along one direction. If D is how full the record is, from 0 (none) to 1 (complete), the strongest violation left is S² = 8 - 4D² (`recorded_chsh_le`, `recorded_chsh_reach`; D is `sin t` there, and the settings lie in a plane through the recorded direction). So S falls smoothly from 2√2 to 2, and the local bound is still broken until the record is complete (`recorded_no_threshold`).
   - What the bond loses, the record gains. The same test between one half and the record reaches at most S² = 4D², so the two shares add up to 8 - 4D² + 4D² = 8, however full the record is (`budget_split`, `budget_reach`).
   - What the record gains is a weaker kind of correlation. Its share never passes the local 4, and it knows both halves equally well although it met only one (`record_corr_far`). A bond at full strength has room for one partner; what the record holds can be shared.
   - It doesn't hold for every disturbance. Noise that weakens the correlation equally in every direction stops the violation before the correlation is gone, once less than 1/√2 of it is left (`noise_threshold`).
   - This shows that the bond weakens without a threshold. It doesn't settle when, or whether, one result becomes the only one (question 6).
5. **Objective-collapse models.** *Does my model take a position?* Yes, it follows from 4. If disturbance is the only thing that weakens the bond, no extra process breaks it at large masses, so my model disagrees with GRW and Penrose-type models. Experiments can test this.

### Open

6. **Do the other outcomes also occur?** With no threshold, nothing special happens at a measurement that would pick one result for everyone. Two readings fit, with the same mathematics:
   - *Many-worlds:* the bond spreads to the detector, the room and the observer, and every result occurs, each in its own branch.
   - *Relational:* a result is definite only relative to whatever holds a record of it.

   My model doesn't choose between them. From inside, both look the same: one result, and records that agree whenever they are compared.

---

## 7. Phrasings to use and avoid

**Use**
- "The interval along a null path is zero."
- "The correlation is a property of the joint statistics of the whole setup."
- "The bond is relational: it fixes how the outcomes relate, never either outcome alone."
- "The relation is set at the source. The answers are not."
- "The bond lasts until something disturbs it."
- "Each side's local statistics are independent of the distant setting."
- "Settings stay independent; outcomes are correlated beyond the classical bound."

**Avoid**
- Any game-style bonus that belongs to one player (it improves that player's own rolls, which is the model Bell rules out).
- "The relation was there from the start" on its own (sounds like preset answers; add that the answers were not).
- "Photons don't experience time" (undefined: no rest frame).
- "Bob is brought closer to Alice's reality" (sounds like a local effect on Bob; say "the joint history is aligned").
- "The choices are correlated" (the settings are measured to be independent; the outcomes are what correlate).

---

## References

- J. S. Bell, "On the Einstein Podolsky Rosen paradox," *Physics* 1, 195 (1964).
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Phys. Rev. Lett.* 23, 880 (1969). (CHSH)
- O. Costa de Beauregard, "Méchanique quantique," *C. R. Acad. Sci.* 236, 1632 (1953). (Zigzag)
- V. Coffman, J. Kundu, W. K. Wootters, "Distributed entanglement," *Phys. Rev. A* 61, 052306 (2000). (Monogamy)
- B. Toner, F. Verstraete, "Monogamy of Bell correlations and Tsirelson's bound," arXiv:quant-ph/0611001 (2006).
- J. G. Cramer, "The transactional interpretation of quantum mechanics," *Rev. Mod. Phys.* 58, 647 (1986).
- C. Rovelli, "Relational quantum mechanics," *Int. J. Theor. Phys.* 35, 1637 (1996).
- B. Hensen et al., *Nature* 526, 682 (2015). (Delft)
- B. Hensen et al., second run of the Delft experiment, arXiv:1603.05705 (2016).
- H. Terashima, M. Ueda, "Einstein-Podolsky-Rosen correlation in a gravitational field," *Phys. Rev. A* 69, 032113 (2004).
- L. K. Shalm et al., *Phys. Rev. Lett.* 115, 250402 (2015). (NIST)
- M. Giustina et al., *Phys. Rev. Lett.* 115, 250401 (2015). (Vienna)
- BIG Bell Test Collaboration, *Nature* 557, 212 (2018).
- J. Handsteiner et al., *Phys. Rev. Lett.* 118, 060401 (2017); D. Rauch et al., *Phys. Rev. Lett.* 121, 080403 (2018). (Cosmic Bell)
- S. Storz et al., *Nature* 617, 265 (2023). (ETH Zurich)
- H. de Riedmatten et al., "Direct measurement of decoherence for entanglement between a photon and stored atomic excitation," *Phys. Rev. Lett.* 97, 113603 (2006), arXiv:quant-ph/0606249.
- C. Clausen et al., "Quantum storage of photonic entanglement in a crystal," *Nature* 469, 508 (2011), arXiv:1009.0489.
- X. Liu et al., "Heralded entanglement distribution between two absorptive quantum memories," *Nature* 594, 41 (2021), arXiv:2101.04945.
