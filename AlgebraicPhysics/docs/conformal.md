# Tessarines and a null pair: the conformal algebra Cl(4,1)

Part of [AlgebraicPhysics](../README.md). Started 2026-12-21. Lean: [`Conformal.lean`](../Conformal.lean).

## Question

Space's algebra Cl(3,0) with one more pair of directions, `e₊` (square `+1`) and `e₋` (square `−1`), is the
conformal geometric algebra Cl(4,1). Its null pair `n = e₋ + e₊`, `n̄ = e₋ − e₊` squares to zero. How do the
tessarines sit in this algebra, and what does the null pair add to them?

Each claim below says whether it is **proved** (in `Conformal.lean`, from the fifteen generator relations in any
ring), **established** (standard mathematics, not formalized here), **derived** (an argument from the proved
pieces), or a **hypothesis**.

## 1. The tessarines are inside, with `i` central

**Proved.** Take

| tessarine | element | square | role |
|---|---|---|---|
| `i` | `I₅ = e₁e₂e₃e₊e₋` | `−1` | central: commutes with everything |
| `j` | `E = e₊e₋` | `+1` | the null pair's plane |
| `k` | `I₃ = e₁e₂e₃` | `−1` | space's pseudoscalar |

with `k = i·j` (`I3_mul_E`, `E_mul_I3`, `I5_comm_*`). The repo's `Tess` maps in as a ring map (`ofTess_mul`).
The naming matches `Dirac.lean`: `i` is the vector phase (it acts the same everywhere), `k` the axial phase.

## 2. `j` is made of the null pair

**Proved.** `n² = n̄² = 0` (`n_sq`, `nb_sq`), and

```
n̄ n = −2(1 + j)        n n̄ = −2(1 − j)
n n̄ + n̄ n = −4         n n̄ − n̄ n = 4j
```

(`nb_mul_n`, `n_mul_nb`, `n_nb_anticomm`, `n_nb_comm`). So the tessarine idempotents `(1 ± j)/2`, the two halves
of the j-split, are the null pair's two products in either order, divided by `−4`. The anticommutator of the pair
is a scalar; its commutator is `j`.

This is the rotor note's "distinction that squares to 0": each of `n`, `n̄` is invisible to itself, and they
see each other only. Their meeting gives a scalar (the symmetric part) and `j` (the order in which they met).

## 3. Tessarines on the diagonal, the null pair off it

**Proved.** `j n = −n`, `n j = n`, `j n̄ = n̄`, `n̄ j = −n̄` (`E_mul_n`, …). So `n` carries the `+` half to the
`−` half and `n̄` carries it back. With the idempotents on the diagonal and the nulls off it, the pair's algebra
Cl(1,1) is the 2 × 2 real matrices: **hyperbolic numbers plus the null pair**. With the central `i`, it is the
2 × 2 complex matrices: **tessarines plus the null pair**. `k` anticommutes with the nulls (`I3_anticomm_*`),
since it is `i·j` and `j` does.

**Proved.** Space commutes with all of it: `j` commutes with `e₁ e₂ e₃` (`E_comm_e*`), and the rotation bivectors
commute with `n`, `n̄`, `j` and `k` (`b*_comm_*`). The other factorization, Cl(3,0) ⊗ Cl(1,1), is
`fᵢ = eᵢ j`: a copy of space's algebra commuting with `e₊` and `e₋`, whose pseudoscalar is the central `i`
(`f_comm_*`, `f_sq`, `f_anticomm`, `f123`).

**Established.** Counting dimensions (4 · 8 = 32), Cl(4,1) is the quaternion rotors tensored with
(tessarines + null pair), which is `M₂(Cl(3,0))`: the Vahlen matrices `[a b; c d]` acting on space by
`x ↦ (ax + b)(cx + d)⁻¹`, the conformal maps of 3-space.

## 4. What the null pair adds: the second axis

**Derived.** The hypothesis document (Section 7) and `TwoAxes.lean` found that the tessarines are one commuting
family about one axis, through `0` and `∞` on the sphere of directions, and that a second axis needs maps with
other fixed points, outside the tessarine layer. Cl(4,1) has exactly this shape. The diagonal, which commutes with
`j`, is the maps that fix the origin and infinity: rotations and dilations. The off-diagonal is the null pair:
translations (built on `n`, infinity) and transversions (built on `n̄`, the origin), which move those fixed
points and do not commute with `j`. **Tessarines + null pair is the tessarine layer completed by the moves that
change its fixed points.**

## 5. Points with the quotient deferred

**Proved.** The point `p/q` of space, `p ∈ ℤ³`, is

```
X = q² n̄ + 2q p + |p|² n
```

integer and quadratic in the pair, with the quotient by scale left undone.

* Every point is null (`point_null`).
* Two points compare by `XY + YX = −4 |r p − q s|²` (`point_inner`): the squared distance, read at the common
  scale `q r` instead of dividing.
* **Translation is unquotiented addition.** `T = 2s − t n` has `T T̃ = 4s²` and sends `p/q` to
  `(s p + q t)/(q s)`, the pair sum as written, never reduced (`transl_rev`, `transl_point`).
* **Dilation is `j`.** `D = (a + b) + (a − b) j`, which is twice `a(1 + j)/2 + b(1 − j)/2`, has `D D̃ = 4ab` and
  scales by `b/a`, with no square root (`dil_rev`, `dil_point`). The scale factor is a ratio of the two halves'
  weights.
* Rotations commute with `n` and `n̄`, so they fix the origin and infinity (Section 3).

**Derived.** The pair's special values land as COTT expects: `p = 0` gives `q² n̄` (the origin), `q = 0` gives
`|p|² n` (infinity, a point like any other), and `0/0` gives `0`, which is not a point at all.

## 6. The Dirac reading

**Proved.** `γ⁰ = e₊` and `γᵏ = eₖ e₊` satisfy the Minkowski Clifford relation (`gamma_sq`, `gamma_anticomm`),
each anticommutes with `j` (`gamma_anticomm_E`), `γ⁰γ¹γ²γ³ = k` (`gamma0123`) and `i γ⁰γ¹γ²γ³ = −j`
(`gamma5`), the same sign as `Clifford.gamma5`. The null pair is the time direction split by chirality:
`n = γ⁰(1 + j)`, `n̄ = −γ⁰(1 − j)` (`n_eq_gamma`, `nb_eq_gamma`).

**Established.** Cl(4,1) is the 4 × 4 complex matrices, the Dirac algebra: the conformal algebra of Euclidean
3-space and the algebra of Dirac spinors are one algebra.

So one element, `j`, plays three parts: the j-split of the tessarines, the dilation of space, and the chirality of
the Dirac reading. In the plane of `e₊, e₋`, `j` generates boosts, so in conformal terms **a change of scale is a
boost in the null plane**.

## Unforced bits

* **`γ⁰ = e₊`.** The Dirac reading picks `e₊` as time. Any unit vector of square `+1` gives a Dirac set the same
  way; `e₊` is the one that makes `j` the chirality. Nothing in the relations forces it.
* **Which imaginary unit is `i`.** Swapping `i` and `k` (fixing `j`) is an automorphism of the tessarines. Here
  the central one is called `i` so that it matches `Dirac.lean`'s vector phase.

## Open

* **Hypothesis: orders of magnitude are the rapidity of `j`.** The scalar that `ε` became (orders of magnitude,
  in the tessarine derivation) would be the boost parameter of `j` in the null plane, and dilation by `b/a` its
  rational form. Not yet tested against `Orders.lean`.
* **Hypothesis: the null pair is what couples the Weyl halves.** `n` and `n̄` move between the halves of `j`, as
  mass does in `Dirac.lean`. Whether the mass pairing is a null-pair term is not checked.
* **Vahlen matrices in Lean.** `M₂(Cl(3,0))`, and `MotionClass.lean`'s `trace²/det` classification lifted from
  the sphere's Möbius maps to the conformal maps of 3-space.
* **Is dilation = chirality physical?** Under this identification they are one element. That may be a
  coincidence of the choice `γ⁰ = e₊`; it needs a test that would come out differently if it were.
