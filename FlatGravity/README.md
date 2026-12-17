# FlatGravity

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

**Two pages, kept apart.** This one says what is proved. The working note,
[Gravity as Slow Time in Flat Space](docs/flat-gravity.md), holds the interpretation, the checks outside Lean and the
questions still open.

## Question

If gravity is slow time and space is not curved, why does light bend twice as much as slow clocks alone would bend it?

## Status

Last change 2026-12-17. Everything in this section is proved in `Bending.lean`. It is standard general relativity around
a mass that does not spin, in Painlevé–Gullstrand coordinates, to leading order in the mass. It predicts nothing new.

Units have `G = c = 1`. `M` is the mass, `b` the closest approach of the ray, and `w` the velocity of free fall from far
away, with `w² = 2M/r`.

### Flat space, slow clocks

* **Space is flat.** At one moment distances are Euclidean (`interval_flat`). A falling clock keeps the common time
  (`interval_fall`), and a hovering clock runs at `√(1 − w²)` (`interval_hover`).
* **It is the Schwarzschild interval**, in the radial direction, after a shift of the time coordinate
  (`interval_schwarzschild`).
* **Neighbouring free-fall frames differ by a boost and no turn**, because `w` does not swirl (`flow_curl`, `ray_boost`).

### The two halves

* **The pull.** Each boost along a ray is a step of `w` and a pull (`ray_split`). The pull is Newton's `M/r²`
  (`pull_eq`), the gradient of the `w²/2` that slows a hovering clock (`pull_grad`). Over the whole path it gives `2M/b`
  (`pull_total`).
* **The turn.** The steps of `w` add up to zero, but boosts do not commute (`boost_comm`). Taken in order they leave a turn
  by the area `w` sweeps (`boost_split`).
* **They are equal at every point of the path**, not only in total (`swept_eq_pull`).
* **That equality is inverse-square gravity.** For any other inflow `w² = F(r)`, the two agree at every distance only if
  `F = c/r` (`double_iff`).

### The bending

* **Light bends by `4M/b`** (`bend_light`). `second` solves the transport of the ray at second order in `w`
  (`second_deriv`), starts from nothing (`second_start`) and ends with only a sideways part (`second_end`).
* **Light is not special.** At speed `v` the bending is `2M/b + 2M/(b v²)` (`bend_eq`). The turn is the same at every speed. Only
  the pull depends on it, and at `v = 1` the two happen to match.
* **Round a circular orbit the same turn is `2πM/r`** (`orbit_turn`).

### Assumed, not proved

* `w² = 2M/r`, the speed of a fall from far away. It is put in, not derived from a field equation.
* Hamilton's equations for the ray, which is special relativity in each free-fall frame. They are stated in the file and
  the proofs start from them.
* The swept turn and the pull are taken along the undisturbed straight line.

### Limits and open

* Leading order only. `transport_remainder` gives exactly what second order leaves out of the transport equation.
  **Open:** a bound on the true ray.
* Only space is flat here. Spacetime is still curved, as tides show.
* A mass that does not spin. **Open:** how far this goes with spin. See the note.
* `orbit_turn` is one part of a gyroscope's precession. **Open:** the whole of it, `3πM/r` per orbit.

## From CottLean

**Imports:** nothing. `Bending.lean` uses only Mathlib: real powers, derivatives, limits and 3 × 3 matrices.

**Where it departs:** nowhere. It uses none of the specification's pairs or choices.

## Files

| file | contents |
|---|---|
| `Bending.lean` | `interval`, `interval_flat`, `interval_fall`, `interval_hover`, `interval_schwarzschild`; `K`, `J`, `boost_comm`, `boost_split`; `ray_boost`, `ray_split`, `transport_remainder`; `flowX`, `flowY`, `flow_sq`, `flow_curl`, `pull`, `pull_eq`, `pull_grad`, `swept_eq_pull`; `double_iff`; `swept`, `along`, `second`, `second_deriv`, `second_start`, `second_end`, `pull_total`; `bend`, `bend_eq`, `bend_light`; `orbit_turn` |
| `docs/flat-gravity.md` | a working note, interpretation rather than results: slow time in flat space, mapped onto standard terms, with the numerical check and the open questions |

## Building

```
lake build FlatGravity
```

`lake build` builds it too, as a default target. `lake env lean AxiomCheck.lean` checks its axioms.
