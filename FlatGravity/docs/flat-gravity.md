# Gravity as Slow Time in Flat Space

A working note that maps my intuition about time and gravity onto standard physics. It marks which parts are established, which are proved here, and which are my interpretation. Names in `code` are theorems in [`Bending.lean`](../Bending.lean). Units have `G = c = 1`.

---

## 1. The claim in one paragraph

Time is an accumulation of phase residuals over transformations that do not commute, and gravity is slow time, with no curvature of space. The test is light. Slow clocks alone bend it by `2M/b`, and it is seen to bend by `4M/b`. The answer found here: the missing half is itself a residual. Along the ray the free-fall frames differ by boosts. Those boosts add up to zero, but they do not commute, and what they leave behind is a turn of `2M/b`.

## 2. Vocabulary map

| My term | Standard term | Notes |
|---|---|---|
| Gravity with no space curvature | Painlevé–Gullstrand coordinates; the river model | Space at one moment is flat. Spacetime is not. |
| Slow time | Gravitational time dilation | A hovering clock moves at `w` against free fall and runs at `√(1 − w²)` (`interval_hover`). |
| Residual of non-commuting transformations | Wigner rotation; Thomas precession | What is left when boosts in different directions are combined and their sum is zero. |
| The pull | Newtonian deflection, the equivalence-principle half | `2M/b` (`pull_total`). |
| The turn | The half usually credited to curved space | `2M/b` (`second_end`). Which name it gets depends on how spacetime is sliced. |

## 3. Status of each claim

**Established physics**
- Light bends by `4M/b`, and the half from clocks alone is `2M/b`.
- Around a mass that does not spin, general relativity has slices of exactly flat space.
- Two boosts in different directions combine to a boost and a rotation.

**Proved here**, to leading order in `M`
- The turn equals the pull at every point of the path (`swept_eq_pull`), and the total is `4M/b` (`bend_light`).
- The two are equal only for `w² ∝ 1/r` (`double_iff`). In this picture the factor 2 is a mark of inverse-square gravity.
- Everything gets the same turn, whatever its speed (`bend_eq`). Light is not pulled twice as hard. Slow matter is pulled so much more that its turn goes unnoticed.

**My interpretation**
- That the flat slicing is the right one to take as real. General relativity treats the slicings as equal, and no experiment described here tells them apart.

**Hypothesis, not supported yet**
- That time itself is accumulated phase residual. Nothing here tests it: the proofs take time as given and find a residual in direction, not in time.

## 4. Numerical check

Done outside Lean on 2026-12-17, with `M/b = 10⁻⁴`, by following the full equations of the ray. The script is not kept in the repository.

| Case | Bending, in units of `M/b` |
|---|---|
| Light, slow clocks only | 2.000 |
| Light, flat space with inflow | 4.001 |
| Finite boosts taken once round the loop of `w` | 2.000 |
| Matter at `0.1`, `0.5`, `0.9`, less Newton's `2/v²` | 2.061, 2.004, 2.001 |

## 5. Open questions

1. **Where does `w² = 2M/r` come from?** It is put in by hand. A derivation from residuals would be the real test of the idea.
2. **Spin.** Garat and Price ([gr-qc/0002013](https://arxiv.org/abs/gr-qc/0002013)) found no conformally flat slices of a spinning (Kerr) black hole, within a class of slicings, with the obstruction at second order in the spin. A later paper ([arXiv:1908.03456](https://arxiv.org/abs/1908.03456)) reports that no change of coordinates makes its space flat beyond linear order. So "no space curvature" seems to hold for slow spin and not in general. This is the strongest objection to the claim as stated.
3. **Gravitational waves.** They stretch space with no mass present. I have not checked what they look like in this picture.
4. **Gyroscopes.** The turn round a circular orbit is `2πM/r` (`orbit_turn`), the share of the geodetic precession `3πM/r` usually credited to curved space. The other `πM/r` is not derived here.
5. **Time as residual.** It needs a statement that could fail. One candidate: obtain the slow clock rate `√(1 − w²)` as a phase gathered over non-commuting steps, without assuming it.
6. **Is this reading known?** One quick search found no source that ties the second half of light bending to the Wigner rotation in these coordinates. That is not a literature review.
