# Particles on the tessarines: a formal sketch

Part of the [`AlgebraicPhysics`](../README.md) experiment. A back-of-the-envelope formal definition, not an
implementation guide. *Status: drafted 2026-12-17. The algebra marked **proved** is in `Particles.lean`. The rest is
derived on paper or a hypothesis, as each item says.*

The idea, in the user's words: a lattice whose points carry field values that are Clifford numbers; particles that
are values of the same kind with a moving coordinate; each particle couples to some fields, changes them near it, and
is pulled along their gradients. Two decisions shape it here.

- **The field is not a state.** It is computed from the particles' positions, and only ever read at a particle. The
  state is the particles.
- **Nothing physical is imposed.** Relativity is not added as a rule. The values are tessarines, the rational algebra
  that already carries it, and what follows is read off the algebra.

## 1. The algebra

`T = ℚ[i, j]`, with `i² = −1`, `j² = +1`, `k = ij`, all commuting (`MotionClass.lean`, `Tess`). Over the integers
for proofs, over ℚ where a quotient is finally taken.

- **The split** (established, `Spinor.lean`). `e± = (1 ± j)/2` are idempotents, and `x = x₊e₊ + x₋e₋` with
  `x± ∈ ℚ[i]`. Multiplication is componentwise on the halves.
- **The norm** `N(x) = x₊·x₋ ∈ ℚ[i]`, multiplicative. `x · conjJ(x) = N(x)`, where `conjJ` (`j ↦ −j`) swaps the
  halves (**proved**, `mul_conjJ`). So `x⁻¹ = conjJ(x) / N(x)`, a deferred quotient: the pair `(conjJ x, N x)`.
- **The zero divisors** are `x₊ = 0` or `x₋ = 0`: the only places the inverse fails.
- **The real slice** `t + s·j` (no `i`, `k`) has `N = t² − s²` (**proved**, `real_norm`). There the zero divisors are
  `t = ±s`: the light cone of 1+1. Nobody put it there. It is where the algebra cannot divide.

## 2. The state

A finite set of particles. Particle `p` has

| part | value | meaning |
|---|---|---|
| label `c_p` | an element of `T`, fixed by its type | which fields it couples, and how: `c_p = c_i·i + c_j·j` couples `i` with `j` |
| position `x_p` | an element of `T` | an event; its real slice is a point of 1+1 spacetime |
| velocity `u_p` | an element of `T` with `N(u_p) = 1` | a unit: a direction in spacetime, on its shell |

There is no field array and no global time. Each particle has its own step count, its proper time.

## 3. The field, computed

The field at a point `x`, read only where a particle is:

  `F(x) = Σ_q c_q · (x − x_q)⁻¹`, summed over the other particles' worldline points.

The kernel is the algebra's own inverse, the least structure there is. What it does depends only on the algebra.

- **In ℂ** (the `i` slice) it is the 2D Coulomb or point-vortex field `Σ c/(z − z_q)` (established).
- **In the split-complex slice** it is singular exactly on the light cone of each source, past and future alike,
  because `N(Δ) = N(−Δ)`. So the field is dominated by sources at null separation, and it is time-symmetric
  (derived). That is the shape of Wheeler–Feynman action at a distance, half retarded and half advanced. It comes
  out of choosing the inverse; it is not put in.
- **At exactly null separation** the quotient is not taken. The term is kept as the pair `(conjJ Δ, 0)`, a value of
  the zero layer, `ω` times larger than any non-null term (hypothesis: that the zero layer's orders are the right way
  to rank them, so that null sources decide the field and the rest is a correction of lower order).

## 4. The coupling

A particle feels the product `c_p · F(x_p)`. On the halves it is `(c₊F₊, c₋F₋)`, so each chirality couples on its
own. In the basis, for `c = c_i·i + c_j·j` (**proved**, `coupling_parts`):

- **scalar part** `−c_i F_i + c_j F_j`: the `i` field and the `j` field enter with opposite signs, because
  `i² = −1` and `j² = +1`. The signature is the algebra's.
- **`k` part** `c_i F_j + c_j F_i`: the cross term, since `i·j = k`. This is the "gradient between `i` and `j`" the
  particle is pulled along. It is a part of the same product, not a second rule.

## 5. The step

One step of particle `p`, with `Δτ` a rational step of proper time:

1. **Turn the velocity.** Let `a` be the pure part of `Δτ · g · c_p · F(x_p)`, its `j` and `k` components, `g` a
   coupling strength. `F` itself is the force, not its derivative: `(x − x_q)⁻¹` is already the gradient of the
   algebra's potential `log N(x − x_q)`, as `1/z` is in 2D electrostatics. (A first trial with `F′`, which goes as
   `Δ⁻²`, blew up at every near-null crossing.) Then `u_p ← u_p · (1 + a)(1 − a)⁻¹`, the Cayley transform.
2. **Move.** `x_p ← x_p + Δτ · u_p`.

Read off the algebra:

- **The shell is kept exactly.** For any integer or Gaussian `m ≠ 0`, `N(m + a) = N(m − a)` exactly when `a` has no
  `1` or `i` part (**proved**, `cayley_balanced_iff`). So `(m + a)/(m − a)` has norm 1, and the velocity stays on its
  shell with no rescaling (**proved**, `turn_keeps_norm`). A `j` turn is a rational boost
  (`(1 + j/2)/(1 − j/2) = (5 + 4j)/3`, velocity `4/5`), a `k` turn a rational rotation, and nothing can push a
  velocity past the light cone. That is the relativistic velocity rule, and it falls out of keeping `N`.
- **The `1` and `i` parts do not turn.** They would change the norm: `i` is the overall phase (`Spinor.lean`), and
  `1` a rescaling. So only the `j` and `k` parts of the coupling turn a particle, the cross term among them. What the
  scalar part means, perhaps an energy, is open.
- **The step is reversible by construction.** Each part is a shear: the velocity turned by something that depends
  only on positions, then the positions moved by something that depends only on the velocity. Each is undone
  exactly, by `(1 − a)(1 + a)⁻¹` and by subtracting `Δτ · u_p` (derived; the bijection is immediate).

## 6. One history, not a stepper

Because the field at `x_p` sums over other worldlines at null separation, past and future, a particle's step needs
points of other particles' worldlines that are not yet computed. A **history** is a set of worldlines in which every
step is consistent with the field the others give it: a fixed point, not an initial-value run (derived). This is the
"bond made whole" of `vexelray-sim-quantum/docs/bonds.md`: the two ends of a null bond are fixed together.

Two readings, both from the algebra, neither chosen yet:

- **Time-symmetric**, as the kernel is. Histories are solved globally. Settings and outcomes are both parts of one
  consistent history, which is where the conjecture puts them.
- **Retarded only**, as a restriction. Then it is a stepper, which is easy to run, and Bell is out of reach for any
  local reading.

## 7. What the audit would read

A detector is made of particles too. A particle whose label has `i` and `j` parts passing a detector whose field has
a gradient is pulled to one side or the other (§4, §5), and its side is its outcome: a Stern–Gerlach reading, with
the outcome fixed by the exact positions and labels, which no ledger holds. Run a small world, map the arrivals to
readings, and hand them to vexelray-sim-quantum's `Audit` and `Observed` with the joint and lag checks.

## 8. The inventory

| element | reason | unforced bits |
|---|---|---|
| tessarines | the algebra already carrying spinors, chirality and 1+1 | 0 |
| field = Σ label × inverse of separation | the algebra's own kernel; the least there is | 0 |
| coupling = the product `c · F` | the algebra's product | 0 |
| turning by Cayley | the rational map from pure elements to units; keeps the shell exactly | ≈ 0 (the factor 1/2 inside it is a convention) |
| `Δτ` | the scale of a step; compared at a stated scale, as the audit requires | a scale, not a rule |
| the labels present | which particle types exist | the model's content, to be counted per world |

## 9. Open

- **3+1.** Tessarine positions give 1+1 on the real slice and complex null planes off it, not the 3+1 cone. In
  `Spacetime.lean`, 3+1 events are Hermitian matrices `ψψ†` built from tessarine spinors. Whether positions should be
  those is open.
- **Existence of a history.** Whether a consistent history exists for a given set of particles, and whether it is
  unique, is open. If not unique, which one is realised is a further question, and possibly where chance lives.
- **The lattice.** Where positions live: ℚ-tessarines, or a lattice such as ℤ[ζ₁₂] with its window. On a lattice with
  exact null points, the zero layer's ranking (§3) is needed; on ℤ[√3]-type lattices there are no null points at all.
- **Non-commutativity.** Tessarines commute, so a label never precesses. Precession, and the second axis of
  `TwoAxes.lean`, would need 2×2 matrices over ℤ[i] as labels.

## 10. First runs (2026-12-17)

`HistoryTest` in vexelray-sim-quantum explores this numerically, in floating point, on the real slice in light-cone
coordinates `x± = t ± s`. It is an exploration, not an exact candidate.

**A ticking particle makes two null waves** (derived, then checked numerically). On the halves the kernel is
`1/(x₊ − x_q₊)` and `1/(x₋ − x_q₋)`, so each half depends on one null coordinate only. A particle moving uniformly
and ticking every `Δτ` puts a lattice of poles on each half, spaced `δ± = u±Δτ`, and the sum is
`(π/δ) cot(π y/δ)`: one wave running left, one running right, each with the Doppler-shifted period of the tick. The
sum agrees with the cotangent to 10⁻⁴ at 200,000 ticks (`aTickingSourceMakesTwoNullWaves`). Since `u₊u₋ = 1`,
`δ₊δ₋ = Δτ²`, and the phase `2π(x₊/δ₊ + x₋/δ₋)` has `ω² − k² = (4π/Δτ)²`: a dispersion of the de Broglie form, the
tick playing the Compton period (derived; that this is the matter wave is a hypothesis). Nobody put a wave in: it is
the field of a clock.

**A time-symmetric history of two particles** (`dampedAndShorter`). One particle labelled `1`, one labelled `j`, at
rest, 10.37 apart; each worldline is recomputed in the other's whole field, past and future, until nothing changes.

| ticks `T` | `g = 10⁻⁶` | `g = 10⁻⁵` | `g = 10⁻⁴` |
|---|---|---|---|
| 25 | found, unique | found, unique | found, unique |
| 100 | found, unique | found, unique | not found |
| 400 | found, unique | not found | not found |

"Found, unique" means that plain iteration settles to a residual below 10⁻¹⁰ within a few passes, and that two
different first guesses land on the same history, with end separations agreeing to 10⁻⁸. "Not found" means no
setting found it: plain iteration or damped (mixing 0.3 or 0.05 of each pass), 400 passes. The line falls roughly
at `g·T ≈ 10⁻³`.

What this shows and what it doesn't:

- For weak coupling over a short span a consistent time-symmetric history exists, and it is unique and reached
  from either guess. The two-way dependence is not an obstacle in itself.
- Beyond that, the history is not found by iteration. That is not evidence that none exists. It is evidence that
  the near-null terms, which §3 says dominate, make the map from guess to answer far from a contraction: a small
  change in one worldline moves the other's near-null crossings, and through them everything. A solver suited to
  this, Newton on the whole history or a continuation in `g`, is the next step. And if several histories exist
  there, then §9's question of which one, and whether that is where chance comes in, becomes concrete.
- The kernel is integrable only because ticks are discrete. Each tick lands near, but not on, the other's null
  lines, and how near depends on the separation in units of the tick (not yet explored). On an
  exact lattice that offset is algebraic, and the zero layer of §3 decides what an exact hit means.
