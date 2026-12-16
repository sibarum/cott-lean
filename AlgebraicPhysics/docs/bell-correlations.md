# Bell Correlations as Macro Entanglement

A working note that maps my intuition about Bell correlations onto standard physics terminology. It marks clearly which parts are established physics and which parts are my interpretation.

---

## 1. The claim in one paragraph

Bell correlations are **macro entanglement**: the correlation is a property of the whole experimental setup (source, both detectors, both setting choices), not of the particles alone. Along a photon's path the spacetime interval is zero, so the creation event and both detection events are "pinched" together. No signal is sent and nothing travels backward. Each side's setting choice is free and each outcome is random, but the *joint* outcome depends on the angle between the two choices. The rotational symmetry of the entangled state is why nothing absolute gets fixed at either end, only the relation between them, and that is why the link can't be used to send a message.

---

## 2. Vocabulary map

| My term / image | Standard term | Notes |
|---|---|---|
| Macro entanglement | Entanglement as a property of the joint system; nonseparability; correlations in the joint statistics | The correlation is only visible when both sides' records are compared. |
| Photons don't experience time | The spacetime interval (proper time) along a null path is zero | Say it this way. "A photon's experience" is undefined because a photon has no rest frame. |
| The pinch | Zero-interval connection between emission and absorption events | My version: an atemporal adjacency, *not* a backward signal. |
| Two threads meeting at the source | The "zigzag" (Costa de Beauregard): detector A → source → detector B | Both legs are null paths for photons. |
| Spacetime crochet | Retrocausal / time-symmetric interpretations (broad family) | Mine differs: no backward-propagating influence, only zero-interval identity. |
| Striking a hole | Measurement event; the interaction that makes an outcome definite | |
| The stitch attaches to whatever requires the information | Relational quantum mechanics (Rovelli); the absorber's role in the transactional interpretation (Cramer) | The detector is an active participant. |
| Abelian field carrying non-abelian information | The EM field is a U(1) (abelian) gauge field; polarization measurements in different bases don't commute (SU(2)-type structure) | The non-commuting part is what produces the cosine curve. |
| Alignment of reality, not transfer of information | No-signaling theorem; nonlocal correlation without communication | The alignment belongs to the joint history, not to Bob's local state. |
| Shared luck stat | Correlation function E(a, b), set by the relative angle between settings | Each roll is random on its own; the shared bonus depends on both angles. |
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
- A local model in which each pair carries preset properties (a "luck stat rolled at the source") gives at most the straight-line pattern, e.g. -1 + 2θ/π for spin.
- CHSH bound: local models give S ≤ 2. Quantum mechanics allows up to 2√2 ≈ 2.83 (Tsirelson bound).
- Conservation and rotational symmetry explain the *shape* of the correlation but not the violation. A local model with the same symmetry still can't reach the cosine.

### 3.3 No-signaling
- Bob's results on their own are always 50/50, whatever Alice's setting is.
- This is a measurable condition (local statistics don't depend on the distant setting), confirmed in experiments.
- Any model with a link between the two sides has to reproduce it. A relational link does this automatically.

### 3.4 Independence of choices
- Setting sequences from the two sides are recorded and come out statistically independent.
- The correlation is in the *outcomes*, conditioned on the *pair* of settings, never in the settings themselves.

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
| Geneva, Clausen et al. 2011 | Photon stored in a rare-earth-doped crystal | — | CHSH violation after storage and release. |
| Liu et al. 2021 | Two remote quantum memories | — | S = 2.43 ± 0.13 after retrieving both halves. |

**Pattern:** the same quantum correlation appears whether the system is photons, electrons, atoms or macroscopic circuits, and whatever makes the choice (RNG, human, quasar). It is reduced only by experimental imperfection, never by mass or by the type of chooser.

---

## 5. Where my model sits among interpretations

| Interpretation | Core idea | Overlap with mine | Difference |
|---|---|---|---|
| Zigzag (Costa de Beauregard, 1950s) | Correlation runs A → source → B through spacetime | Same geometry | Usually framed as backward causation; mine is zero-interval identity. |
| Transactional (Cramer, 1986) | Offer wave forward, confirmation wave backward; the event is the handshake | Detector is an active participant | Mine has no backward-moving waves. |
| Retrocausal (Price, Wharton) | Future settings constrain past hidden states | Settings shape the origin; locality kept in spacetime | Mine leans on null-interval adjacency instead of explicit retrocausation. |
| Relational QM (Rovelli) | Properties are definite only relative to an interacting system | "The stitch attaches to whatever requires the information" | Rovelli doesn't use spacetime-interval geometry. |
| Superdeterminism | Choices and source were correlated in the distant past | — | Mine keeps choices free and independent. |
| Many-worlds / decoherence views | Entanglement spreads into the apparatus; consistency appears when records meet | Macro entanglement; alignment of the joint history | Mine has a single aligned reality, not branching. |

---

## 6. Open questions in my model

1. **Timed segments.** Bell violation survives when a photon is stored as a matter excitation (real proper time, microseconds or more). Does the pinch not really depend on zero interval, or does the stored excitation still count as part of the light's thread? This needs a definition.
2. **Matter experiments.** In Delft and ETH, entanglement is set up via photons, but each particle then sits in its lab with nonzero proper time before measurement. The same question as (1).
3. **What strikes a hole?** Is one atom absorbing the photon enough, or does it take an irreversible record? This is the measurement problem in my terms.
4. **Formalizing the pinch.** State precisely how the zero-interval connection produces cos(2θ) and not the classical straight line, i.e. where the non-commuting (non-abelian) structure enters.
5. **Objective-collapse models.** GRW and Penrose-type models predict that correlations break down at large masses. Does my model take a position?

---

## 7. Phrasings to use and avoid

**Use**
- "The interval along a null path is zero."
- "The correlation is a property of the joint statistics of the whole setup."
- "The link is relational: it fixes how the outcomes relate, never either outcome alone."
- "Each side's local statistics are independent of the distant setting."
- "Settings stay independent; outcomes are correlated beyond the classical bound."

**Avoid**
- "Photons don't experience time" (undefined: no rest frame).
- "Bob is brought closer to Alice's reality" (sounds like a local effect on Bob; say "the joint history is aligned").
- "The choices are correlated" (the settings are measured to be independent; the outcomes are what correlate).

---

## References

- J. S. Bell, "On the Einstein Podolsky Rosen paradox," *Physics* 1, 195 (1964).
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Phys. Rev. Lett.* 23, 880 (1969). (CHSH)
- O. Costa de Beauregard, zigzag interpretation of EPR (1950s).
- J. G. Cramer, "The transactional interpretation of quantum mechanics," *Rev. Mod. Phys.* 58, 647 (1986).
- C. Rovelli, "Relational quantum mechanics," *Int. J. Theor. Phys.* 35, 1637 (1996).
- B. Hensen et al., *Nature* 526, 682 (2015). (Delft)
- L. K. Shalm et al., *Phys. Rev. Lett.* 115, 250402 (2015). (NIST)
- M. Giustina et al., *Phys. Rev. Lett.* 115, 250401 (2015). (Vienna)
- BIG Bell Test Collaboration, *Nature* 557, 212 (2018).
- J. Handsteiner et al., *Phys. Rev. Lett.* 118, 060401 (2017); D. Rauch et al., *Phys. Rev. Lett.* 121, 080403 (2018). (Cosmic Bell)
- S. Storz et al., *Nature* 617, 265 (2023). (ETH Zurich)
- H. de Riedmatten et al., "Direct measurement of decoherence for entanglement between a photon and stored atomic excitation," arXiv:quant-ph/0606249.
- C. Clausen et al., "Quantum storage of photonic entanglement in a crystal," arXiv:1009.0489.
- X. Liu et al., "Heralded entanglement distribution between two absorptive quantum memories," arXiv:2101.04945.
