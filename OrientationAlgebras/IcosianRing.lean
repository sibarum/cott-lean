import OrientationAlgebras.Icosians

/-!
# The icosian ring: its laws, its turns and all its units

`Icosians.lean` lists 120 icosians and proves that they form a group. This file finishes them.

## What is proved

**The laws of `Twisted.lean`, with coordinates in `ℤ[φ]`.**

* `Gold.mul_eq_zero'`: `ℤ[φ]` has no zero divisors. The field norm `p² + p·q − q²` is multiplicative, and it
  vanishes only at `0` because `√5` is irrational (`sq_eq_five_mul_sq`).
* `star_mul`, `mul_star`, `star_mul_self` and `nrm_mul`: the conjugate reverses the product,
  `Q·Q̄ = Q̄·Q = N(Q)`, and `N` is multiplicative.
* `turn_w`, `nrm_turn`, `turn_mul` and `turn_star_turn`: the turn keeps vectors vectors, multiplies norms by
  `N(Q)²`, composes as the product does, and is undone by `Q̄` up to the scale `N(Q)²`.
* `nrm_eq_zero`: **no singularity.** Only `0` has norm `0`. The trace `2p + q` of `ℤ[φ]` turns the norm into a
  positive definite form on eight integers, `Σ (2p² + 2p·q + 3q²)`, so nothing else can vanish.
* `turn_injective`: a nonzero element turns space and loses nothing.

**Only `±1` turn nothing** (`turn_trivial`). An element of nonzero norm that fixes `i` and `j` (up to its scale)
commutes with them, so it is a scalar. Among the icosians these are `±1` (`icosian_turn_trivial`). So two icosians
turn alike exactly when they are equal or opposite (`icosian_turn_iff`), and the 60 pairs of `icosian_pairs` are
**60 distinct turns**, the icosahedral group.

**The ring and all its units.**

* `comb`: the icosian ring, as the `ℤ[φ]`-combinations of four icosians, `1`, `i`, `½(1 + i + j + k)` and
  `½(φ + (φ − 1)i + j)`. Every icosian is such a combination (`icosian_in_ring`), so this is the `ℤ[φ]`-span of
  the 120 icosians.
* `ring_mul`: the product of two elements of the ring is in the ring. So it is a ring, and contains `1`.
* `nrm_comb`: every element's norm is in `ℤ[φ]`, given by the form `nq` on its coefficients.
* `unit_nq`: the norm of a unit of the ring is a unit of `ℤ[φ]`.
* `ring_norm_one`: **every element of norm `1` is one of the 120.** The trace bounds each coordinate to
  `|p|, |q| ≤ 2`, and a search over those finds nothing else (`search`).
* `ring_unit`: an element whose norm is `u²`, for a unit `u` of `ℤ[φ]`, is `u` times an icosian. For example,
  `u = φᵏ`.

Not formalized, and established: the units of `ℤ[φ]` are `±φⁿ`, and the norm of a unit of the ring is totally
positive, so it is `φ²ᵏ`. With `ring_unit` that makes every unit of the ring `φᵏ` times one of the 120. Also
established, not formalized: this ring is a maximal order.

Elements are stored doubled, as in `Icosians.lean`: `D = 2u`, so the norm of `u` is `1` when `nrm D = 4`.
-/

namespace OrientationAlgebras

namespace Gold

@[simp] theorem p_zero : (0 : Gold).p = 0 := rfl
@[simp] theorem q_zero : (0 : Gold).q = 0 := rfl
@[simp] theorem p_one : (1 : Gold).p = 1 := rfl
@[simp] theorem q_one : (1 : Gold).q = 0 := rfl
@[simp] theorem p_four : (4 : Gold).p = 4 := rfl
@[simp] theorem q_four : (4 : Gold).q = 0 := rfl
@[simp] theorem p_phi : phi.p = 0 := rfl
@[simp] theorem q_phi : phi.q = 1 := rfl
@[simp] theorem p_mk (p q : ℤ) : (⟨p, q⟩ : Gold).p = p := rfl
@[simp] theorem q_mk (p q : ℤ) : (⟨p, q⟩ : Gold).q = q := rfl

/-- The field norm of `p + q·φ`: its product with its conjugate `p + q·(1 − φ)`. -/
def gN (x : Gold) : ℤ := x.p * x.p + x.p * x.q - x.q * x.q

theorem gN_mul (x y : Gold) : gN (x * y) = gN x * gN y := by
  simp only [gN, p_mul, q_mul]; ring

theorem sq_eq_five_mul_sq {r t : ℤ} (h : r ^ 2 = 5 * t ^ 2) : t = 0 := by
  by_contra ht
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have htR : ((t : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ht)
  have hq : ((|(r : ℝ)|) / |(t : ℝ)|) ^ 2 = 5 := by
    rw [div_pow, sq_abs, sq_abs, div_eq_iff htR]
    exact_mod_cast h
  apply h5
  refine ⟨|(r : ℚ)| / |(t : ℚ)|, ?_⟩
  push_cast
  rw [← hq, Real.sqrt_sq (by positivity)]

/-- The field norm vanishes only at `0`, because `√5` is irrational. -/
theorem gN_eq_zero {x : Gold} (h : gN x = 0) : x = 0 := by
  simp only [gN] at h
  have h5 : (2 * x.p + x.q) ^ 2 = 5 * x.q ^ 2 := by linear_combination 4 * h
  have hq := sq_eq_five_mul_sq h5
  rw [hq] at h
  have hp : x.p = 0 := by nlinarith
  ext <;> simp [hp, hq]

/-- **`ℤ[φ]` has no zero divisors.** -/
theorem mul_eq_zero' {x y : Gold} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h' := congrArg gN h
  rw [gN_mul] at h'
  rcases mul_eq_zero.mp (h'.trans rfl) with hx | hy
  · exact Or.inl (gN_eq_zero hx)
  · exact Or.inr (gN_eq_zero hy)

theorem mul_left_cancel' {g x y : Gold} (hg : g ≠ 0) (h : g * x = g * y) : x = y := by
  have h0 : g * (x - y) = 0 := by
    have hp := congrArg Gold.p h
    have hq := congrArg Gold.q h
    simp only [p_mul, q_mul] at hp hq
    ext <;> simp only [p_mul, q_mul, p_sub, q_sub, p_zero, q_zero]
    · linear_combination hp
    · linear_combination hq
  rcases mul_eq_zero' h0 with h1 | h1
  · exact absurd h1 hg
  · have hp := congrArg Gold.p h1
    have hq := congrArg Gold.q h1
    simp only [p_sub, q_sub, p_zero, q_zero] at hp hq
    ext <;> omega

theorem mul_comm' (x y : Gold) : x * y = y * x := by
  ext <;> simp only [p_mul, q_mul] <;> ring

theorem mul_assoc' (x y z : Gold) : x * y * z = x * (y * z) := by
  ext <;> simp only [p_mul, q_mul] <;> ring

theorem one_mul' (x : Gold) : 1 * x = x := by
  ext <;> simp

end Gold

open Gold

namespace GQuat

/-- An element of `ℤ[φ]` as a quaternion. -/
def scalar (g : Gold) : GQuat := ⟨g, 0, 0, 0⟩

/-- Scaling by an element of `ℤ[φ]`. -/
def smulG (g : Gold) (Q : GQuat) : GQuat := ⟨g * Q.w, g * Q.x, g * Q.y, g * Q.z⟩

/-- `i` and `j`. -/
def I : GQuat := ⟨0, 1, 0, 0⟩
def J : GQuat := ⟨0, 0, 1, 0⟩

/-- Unfold a quaternion identity to integer identities and let `ring` close them. -/
macro "gq_ring" : tactic => `(tactic| (ext <;> simp only [GQuat.mul, GQuat.star, GQuat.scalar,
  GQuat.smulG, GQuat.nrm, GQuat.turn, GQuat.neg, GQuat.double, GQuat.one2, Gold.p_add, Gold.q_add,
  Gold.p_sub, Gold.q_sub, Gold.p_mul, Gold.q_mul, Gold.p_neg, Gold.q_neg, Gold.p_zero, Gold.q_zero,
  Gold.p_one, Gold.q_one, Gold.p_four, Gold.q_four, Gold.p_mk, Gold.q_mk] <;> ring))

/-! ## The laws of `Twisted.lean` over `ℤ[φ]` -/

theorem star_mul (P Q : GQuat) : (P.mul Q).star = Q.star.mul P.star := by gq_ring

theorem mul_star (Q : GQuat) : Q.mul Q.star = scalar (nrm Q) := by gq_ring

theorem star_mul_self (Q : GQuat) : Q.star.mul Q = scalar (nrm Q) := by gq_ring

theorem nrm_star (Q : GQuat) : nrm Q.star = nrm Q := by gq_ring

/-- **The norm is multiplicative** over `ℤ[φ]`. -/
theorem nrm_mul (P Q : GQuat) : nrm (P.mul Q) = nrm P * nrm Q := by gq_ring

theorem mul_scalar (P : GQuat) (g : Gold) : P.mul (scalar g) = smulG g P := by gq_ring

theorem scalar_mul (P : GQuat) (g : Gold) : (scalar g).mul P = smulG g P := by gq_ring

theorem smulG_mul (g : Gold) (P Q : GQuat) : (smulG g P).mul Q = smulG g (P.mul Q) := by gq_ring

theorem mul_smulG (g : Gold) (P Q : GQuat) : P.mul (smulG g Q) = smulG g (P.mul Q) := by gq_ring

theorem turn_scalar (g : Gold) (V : GQuat) : turn (scalar g) V = smulG (g * g) V := by gq_ring

/-- The scalar part is only scaled, so vectors stay vectors. -/
theorem turn_w (Q V : GQuat) : (turn Q V).w = nrm Q * V.w := by
  apply Gold.ext <;> simp only [turn, mul, star, nrm, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub,
    Gold.p_mul, Gold.q_mul, Gold.p_neg, Gold.q_neg] <;> ring

/-- **Turns compose as the product does.** -/
theorem turn_mul (P Q V : GQuat) : turn (P.mul Q) V = turn P (turn Q V) := by
  simp only [turn, star_mul, mul_assoc']

/-- **The norm of a turned element is multiplied by `N(Q)²`.** -/
theorem nrm_turn (Q V : GQuat) : nrm (turn Q V) = nrm Q * nrm Q * nrm V := by
  rw [turn, nrm_mul, nrm_mul, nrm_star]
  ext <;> simp only [Gold.p_mul, Gold.q_mul] <;> ring

/-- **The undo**: turning by `Q̄` after `Q` gives `N(Q)²` times what was there. -/
theorem turn_star_turn (Q V : GQuat) : turn Q.star (turn Q V) = smulG (nrm Q * nrm Q) V := by
  rw [← turn_mul, star_mul_self, turn_scalar]

theorem smulG_cancel {g : Gold} (hg : g ≠ 0) {U V : GQuat} (h : smulG g U = smulG g V) : U = V := by
  simp only [smulG, mk.injEq] at h
  ext1
  · exact mul_left_cancel' hg h.1
  · exact mul_left_cancel' hg h.2.1
  · exact mul_left_cancel' hg h.2.2.1
  · exact mul_left_cancel' hg h.2.2.2

/-- `2p² + 2p·q + 3q²`: the trace of the square of `p + q·φ`, summed over both embeddings. -/
def fG (g : Gold) : ℤ := 2 * g.p * g.p + 2 * g.p * g.q + 3 * g.q * g.q

theorem fG_nonneg (g : Gold) : 0 ≤ fG g := by
  simp only [fG]; nlinarith [sq_nonneg (g.p + g.q), sq_nonneg g.p, sq_nonneg g.q]

/-- The trace of the norm is the sum of `fG` over the four coordinates. -/
theorem trace_nrm (Q : GQuat) :
    2 * (nrm Q).p + (nrm Q).q = fG Q.w + fG Q.x + fG Q.y + fG Q.z := by
  simp only [nrm, fG, Gold.p_add, Gold.q_add, Gold.p_mul, Gold.q_mul]; ring

theorem fG_eq_zero {g : Gold} (h : fG g = 0) : g = 0 := by
  simp only [fG] at h
  have hq : g.q = 0 := by nlinarith [sq_nonneg (g.p + g.q), sq_nonneg g.p, sq_nonneg g.q]
  have hp : g.p = 0 := by nlinarith [sq_nonneg (g.p + g.q), sq_nonneg g.p, sq_nonneg g.q]
  ext <;> simp [hp, hq]

/-- **No singularity over `ℤ[φ]`**: only `0` has norm `0`. -/
theorem nrm_eq_zero {Q : GQuat} (h : nrm Q = 0) : Q = ⟨0, 0, 0, 0⟩ := by
  have ht := trace_nrm Q
  rw [h] at ht
  simp only [Gold.p_zero, Gold.q_zero] at ht
  have hw := fG_nonneg Q.w
  have hx := fG_nonneg Q.x
  have hy := fG_nonneg Q.y
  have hz := fG_nonneg Q.z
  ext1
  · exact fG_eq_zero (by linarith)
  · exact fG_eq_zero (by linarith)
  · exact fG_eq_zero (by linarith)
  · exact fG_eq_zero (by linarith)

/-- **Where `N(Q) ≠ 0` the turn loses nothing.** -/
theorem turn_injective {Q : GQuat} (hQ : nrm Q ≠ 0) {U V : GQuat} (h : turn Q U = turn Q V) : U = V := by
  have h' := congrArg (turn Q.star) h
  rw [turn_star_turn, turn_star_turn] at h'
  refine smulG_cancel (fun h0 => ?_) h'
  rcases mul_eq_zero' h0 with h1 | h1 <;> exact hQ h1

/-- A nonzero element loses nothing. -/
theorem turn_injective' {Q : GQuat} (hQ : Q ≠ ⟨0, 0, 0, 0⟩) {U V : GQuat} (h : turn Q U = turn Q V) :
    U = V :=
  turn_injective (fun h0 => hQ (nrm_eq_zero h0)) h

/-! ## Only scalars turn nothing -/

/-- If `Q` fixes `V` up to its scale, it commutes with `V`. -/
theorem commute_of_fix {Q V : GQuat} (hQ : nrm Q ≠ 0) (h : turn Q V = smulG (nrm Q) V) :
    Q.mul V = V.mul Q := by
  have h' := congrArg (fun R => R.mul Q) h
  simp only [turn, mul_assoc', star_mul_self, mul_scalar, smulG_mul, mul_smulG] at h'
  exact smulG_cancel hQ h'

/-- **Only scalars turn nothing**: an element of nonzero norm that fixes `i` and `j` up to its scale has no
vector part. -/
theorem turn_trivial {Q : GQuat} (hQ : nrm Q ≠ 0) (hi : turn Q I = smulG (nrm Q) I)
    (hj : turn Q J = smulG (nrm Q) J) : Q.x = 0 ∧ Q.y = 0 ∧ Q.z = 0 := by
  have ci := commute_of_fix hQ hi
  have cj := commute_of_fix hQ hj
  simp only [GQuat.ext_iff, Gold.ext_iff, mul, I, J, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub,
    Gold.p_mul, Gold.q_mul, Gold.p_zero, Gold.q_zero, Gold.p_one, Gold.q_one] at ci cj
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [Gold.p_zero, Gold.q_zero] <;> omega

end GQuat

open GQuat

/-! ## Only `±1` turn nothing, so the 60 pairs are 60 turns -/

theorem icosian_scalar :
    ∀ D ∈ icosians, D.x = 0 → D.y = 0 → D.z = 0 → D = one2 ∨ D = one2.neg := by
  rw [icosians_eq]; decide +kernel

/-- **Among the icosians only `±1` turn nothing.** In doubled coordinates the scale is `4`. -/
theorem icosian_turn_trivial {D : GQuat} (hD : D ∈ icosians) (hi : turn D I = smulG 4 I)
    (hj : turn D J = smulG 4 J) : D = one2 ∨ D = one2.neg := by
  have hn := icosian_norm D hD
  rw [← hn] at hi hj
  obtain ⟨hx, hy, hz⟩ := turn_trivial (by rw [hn]; decide) hi hj
  exact icosian_scalar D hD hx hy hz

theorem neg_star (Q : GQuat) : Q.neg.star = Q.star.neg := by
  ext <;> simp only [GQuat.neg, GQuat.star]

theorem neg_mul (P R : GQuat) : P.neg.mul R = (P.mul R).neg := by gq_ring

theorem mul_neg (P R : GQuat) : P.mul R.neg = (P.mul R).neg := by gq_ring

theorem neg_neg (Q : GQuat) : Q.neg.neg = Q := by
  ext <;> simp only [GQuat.neg, Gold.p_neg, Gold.q_neg, _root_.neg_neg]

theorem turn_neg (Q V : GQuat) : turn Q.neg V = turn Q V := by
  rw [turn, neg_star, mul_neg, neg_mul, neg_mul, neg_neg, turn]

theorem turn_double (Q V : GQuat) : turn Q.double V = smulG 4 (turn Q V) := by gq_ring

theorem smulG_smulG (g h : Gold) (V : GQuat) : smulG g (smulG h V) = smulG (g * h) V := by gq_ring

theorem mul_one2_double (E : GQuat) : E.mul one2.double = smulG 4 E := by gq_ring

theorem mul_one2_neg_double (E : GQuat) : E.mul one2.neg.double = smulG 4 E.neg := by gq_ring

/-- **Two icosians turn alike exactly when they are equal or opposite.** With `icosian_pairs` and
`icosian_card`, the 120 icosians give 60 distinct turns. -/
theorem icosian_turn_iff {D E : GQuat} (hD : D ∈ icosians) (hE : E ∈ icosians) :
    (∀ V, turn D V = turn E V) ↔ D = E ∨ D = E.neg := by
  constructor
  · intro h
    obtain ⟨F, hF, hEF⟩ := icosian_closed E.star (icosian_star E hE).1 D hD
    have hnE := icosian_norm E hE
    have fix : ∀ V, turn F V = smulG 4 V := fun V => by
      have h1 := turn_mul E.star D V
      rw [hEF, turn_double, h V, turn_star_turn, hnE] at h1
      refine smulG_cancel (g := 4) (by decide) ?_
      rw [h1, smulG_smulG]
    have hF1 := icosian_turn_trivial hF (fix I) (fix J)
    have key : smulG 4 D = E.mul F.double := by
      rw [← hEF, ← GQuat.mul_assoc', mul_star, hnE, scalar_mul]
    rcases hF1 with rfl | rfl
    · rw [mul_one2_double] at key
      exact Or.inl (smulG_cancel (by decide) key)
    · rw [mul_one2_neg_double] at key
      exact Or.inr (smulG_cancel (by decide) key)
  · rintro (rfl | rfl) V
    · rfl
    · exact turn_neg E V

/-! ## The ring

Four icosians, doubled: `1`, `i`, `½(1 + i + j + k)` and `½(φ + (φ − 1)i + j)`. An element of the ring is
`c₀·2 + c₁·2i + c₂·(1 + i + j + k) + c₃·(φ + (φ − 1)i + j)`, doubled, with `cₘ ∈ ℤ[φ]`. -/

/-- The coefficients of an element of the ring. -/
@[ext] structure Coef where
  c0 : Gold
  c1 : Gold
  c2 : Gold
  c3 : Gold
deriving DecidableEq, Repr

/-- `φ − 1`. -/
def phi' : Gold := ⟨-1, 1⟩

/-- The element with coefficients `c`, doubled. -/
def comb (c : Coef) : GQuat :=
  ⟨c.c0 + c.c0 + c.c2 + phi * c.c3, c.c1 + c.c1 + c.c2 + phi' * c.c3, c.c2 + c.c3, c.c2⟩

/-- The coefficients of `D`, if it is in the ring. -/
def coeffs (D : GQuat) : Coef :=
  ⟨(D.w - D.z - phi * (D.y - D.z)).halve, (D.x - D.z - phi' * (D.y - D.z)).halve, D.z, D.y - D.z⟩

/-- Reading the coefficients back. -/
theorem coeffs_comb (c : Coef) : coeffs (comb c) = c := by
  ext <;> simp only [coeffs, comb, phi', Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub, Gold.p_mul,
    Gold.q_mul, Gold.p_halve, Gold.q_halve, Gold.p_phi, Gold.q_phi] <;> omega

/-- **Every icosian is in the ring.** -/
theorem icosian_in_ring : ∀ D ∈ icosians, comb (coeffs D) = D := by
  rw [icosians_eq]; decide +kernel

/-- The four that span it are icosians. So the ring is the `ℤ[φ]`-span of the 120. -/
theorem basis_icosians :
    comb ⟨1, 0, 0, 0⟩ ∈ icosians ∧ comb ⟨0, 1, 0, 0⟩ ∈ icosians ∧
    comb ⟨0, 0, 1, 0⟩ ∈ icosians ∧ comb ⟨0, 0, 0, 1⟩ ∈ icosians := by
  rw [icosians_eq]; decide +kernel

theorem comb_one : comb ⟨1, 0, 0, 0⟩ = one2 := by decide

namespace Coef

def add (c d : Coef) : Coef := ⟨c.c0 + d.c0, c.c1 + d.c1, c.c2 + d.c2, c.c3 + d.c3⟩
def smul (g : Gold) (c : Coef) : Coef := ⟨g * c.c0, g * c.c1, g * c.c2, g * c.c3⟩

end Coef

/-- The products of the four, halved, in coefficients. Row `m`, column `n` is `bₘ·bₙ / 2`. -/
def S00 : Coef := ⟨1, 0, 0, 0⟩
def S01 : Coef := ⟨0, 1, 0, 0⟩
def S02 : Coef := ⟨0, 0, 1, 0⟩
def S03 : Coef := ⟨0, 0, 0, 1⟩
def S10 : Coef := ⟨0, 1, 0, 0⟩
def S11 : Coef := ⟨⟨-1, 0⟩, 0, 0, 0⟩
def S12 : Coef := ⟨⟨-1, 1⟩, ⟨-1, 1⟩, 1, ⟨-2, 0⟩⟩
def S13 : Coef := ⟨0, ⟨-1, 1⟩, 1, ⟨-1, 0⟩⟩
def S20 : Coef := ⟨0, 0, 1, 0⟩
def S21 : Coef := ⟨⟨0, -1⟩, ⟨2, -1⟩, ⟨-1, 0⟩, ⟨2, 0⟩⟩
def S22 : Coef := ⟨⟨-1, 0⟩, 0, 1, 0⟩
def S23 : Coef := ⟨⟨-1, 0⟩, ⟨-2, 1⟩, 1, ⟨-1, 1⟩⟩
def S30 : Coef := ⟨0, 0, 0, 1⟩
def S31 : Coef := ⟨⟨1, -1⟩, 1, ⟨-1, 0⟩, 1⟩
def S32 : Coef := ⟨⟨1, -1⟩, ⟨2, -1⟩, ⟨-1, 1⟩, ⟨2, -1⟩⟩
def S33 : Coef := ⟨⟨-1, 0⟩, 0, 0, ⟨0, 1⟩⟩

/-- The coefficients of the product, halved. -/
def prodCo (c d : Coef) : Coef :=
  open Coef in
  add (add (add (add (smul (c.c0 * d.c0) S00) (smul (c.c0 * d.c1) S01))
            (add (smul (c.c0 * d.c2) S02) (smul (c.c0 * d.c3) S03)))
       (add (add (smul (c.c1 * d.c0) S10) (smul (c.c1 * d.c1) S11))
            (add (smul (c.c1 * d.c2) S12) (smul (c.c1 * d.c3) S13))))
   (add (add (add (smul (c.c2 * d.c0) S20) (smul (c.c2 * d.c1) S21))
            (add (smul (c.c2 * d.c2) S22) (smul (c.c2 * d.c3) S23)))
       (add (add (smul (c.c3 * d.c0) S30) (smul (c.c3 * d.c1) S31))
            (add (smul (c.c3 * d.c2) S32) (smul (c.c3 * d.c3) S33))))

/-- **The ring is closed under the product**: the product of two elements is twice an element. -/
theorem ring_mul (c d : Coef) : (comb c).mul (comb d) = (comb (prodCo c d)).double := by
  ext <;> simp only [comb, prodCo, Coef.add, Coef.smul, phi', phi, S00, S01, S02, S03, S10, S11, S12, S13,
    S20, S21, S22, S23, S30, S31, S32, S33, GQuat.mul, GQuat.double, Gold.p_add, Gold.q_add, Gold.p_sub,
    Gold.q_sub, Gold.p_mul, Gold.q_mul, Gold.p_zero, Gold.q_zero, Gold.p_one, Gold.q_one]
    <;> ring

/-- The norm on the coefficients, quartered. -/
def nq (c : Coef) : Gold :=
  c.c0 * c.c0 + c.c1 * c.c1 + c.c2 * c.c2 + c.c3 * c.c3 + c.c0 * c.c2 + phi * (c.c0 * c.c3) +
    c.c1 * c.c2 + phi' * (c.c1 * c.c3) + phi * (c.c2 * c.c3)

/-- Every element's norm is `4·nq`, so the norm of the undoubled element is in `ℤ[φ]`. -/
theorem nrm_comb (c : Coef) : nrm (comb c) = ⟨4, 0⟩ * nq c := by
  ext <;> simp only [nrm, comb, nq, phi', Gold.p_add, Gold.q_add, Gold.p_mul, Gold.q_mul, Gold.p_phi,
    Gold.q_phi] <;> ring

/-- **The norm of a unit is a unit of `ℤ[φ]`.** In doubled coordinates `1` is `one2.double`, `4`. -/
theorem unit_nq {c d : Coef} (h : (comb c).mul (comb d) = one2.double) : nq c * nq d = 1 := by
  have h1 := congrArg nrm h
  rw [nrm_mul, nrm_comb, nrm_comb] at h1
  have h2 : (⟨16, 0⟩ : Gold) * (nq c * nq d) = ⟨16, 0⟩ * 1 := by
    rw [← h1.trans (by decide : nrm one2.double = ⟨16, 0⟩ * 1)]
    ext <;> simp only [Gold.p_mul, Gold.q_mul] <;> ring
  exact mul_left_cancel' (by decide) h2

/-! ## Every element of norm one is one of the 120 -/

/-- The values of a coordinate with `|p|, |q| ≤ 2`. -/
def small : List Gold :=
  [-2, -1, 0, 1, 2].flatMap fun p => [-2, -1, 0, 1, 2].map fun q => ⟨p, q⟩

theorem mem_small {g : Gold} (hp1 : -2 ≤ g.p) (hp2 : g.p ≤ 2) (hq1 : -2 ≤ g.q) (hq2 : g.q ≤ 2) :
    g ∈ small := by
  obtain ⟨p, q⟩ := g
  interval_cases p <;> interval_cases q <;> decide

/-- **The search**: among the quadruples of small coordinates whose trace is `8`, those in the ring with norm
`1` are the 120. The partial sums prune it. -/
theorem search : ∀ a ∈ small, ∀ b ∈ small, fG a + fG b ≤ 8 → ∀ c ∈ small, fG a + fG b + fG c ≤ 8 →
    ∀ d ∈ small, fG a + fG b + fG c + fG d = 8 → nrm ⟨a, b, c, d⟩ = 4 →
    comb (coeffs ⟨a, b, c, d⟩) = ⟨a, b, c, d⟩ → (⟨a, b, c, d⟩ : GQuat) ∈ icosianTable := by
  decide +kernel

theorem small_of_fG {g : Gold} (h : fG g ≤ 8) : g ∈ small := by
  simp only [fG] at h
  apply mem_small <;> nlinarith [sq_nonneg (g.p + g.q), sq_nonneg g.p, sq_nonneg g.q]

/-- An element of the ring with norm `1` (doubled, `4`) is an icosian. -/
theorem norm_one_mem {D : GQuat} (hR : comb (coeffs D) = D) (h : nrm D = 4) : D ∈ icosians := by
  have ht := trace_nrm D
  rw [h] at ht
  have h8 : fG D.w + fG D.x + fG D.y + fG D.z = 8 := by rw [← ht]; rfl
  have hw := fG_nonneg D.w
  have hx := fG_nonneg D.x
  have hy := fG_nonneg D.y
  have hz := fG_nonneg D.z
  rw [icosians_eq]
  obtain ⟨w, x, y, z⟩ := D
  exact search w (small_of_fG (by simp only at *; linarith)) x (small_of_fG (by simp only at *; linarith))
    (by simp only at *; linarith) y (small_of_fG (by simp only at *; linarith)) (by simp only at *; linarith)
    z (small_of_fG (by simp only at *; linarith)) h8 h hR

/-- **Every element of the ring with norm `1` is one of the 120 icosians.** -/
theorem ring_norm_one {c : Coef} (h : nq c = 1) : comb c ∈ icosians :=
  norm_one_mem (by rw [coeffs_comb]) (by rw [nrm_comb, h]; rfl)

theorem comb_smul (g : Gold) (c : Coef) : comb (Coef.smul g c) = smulG g (comb c) := by
  ext <;> simp only [comb, Coef.smul, smulG, phi', Gold.p_add, Gold.q_add, Gold.p_mul, Gold.q_mul,
    Gold.p_phi, Gold.q_phi] <;> ring

theorem nq_smul (g : Gold) (c : Coef) : nq (Coef.smul g c) = g * g * nq c := by
  ext <;> simp only [nq, Coef.smul, phi', Gold.p_add, Gold.q_add, Gold.p_mul, Gold.q_mul,
    Gold.p_phi, Gold.q_phi] <;> ring

/-- **A unit of norm `u²` is `u` times an icosian**, for a unit `u` of `ℤ[φ]` (`u·v = 1`), such as `u = φᵏ`. -/
theorem ring_unit {c : Coef} {u v : Gold} (huv : u * v = 1) (h : nq c = u * u) :
    ∃ D ∈ icosians, comb c = smulG u D := by
  refine ⟨comb (Coef.smul v c), ring_norm_one ?_, ?_⟩
  · rw [nq_smul, h]
    have : v * v * (u * u) = (u * v) * (u * v) := by
      ext <;> simp only [Gold.p_mul, Gold.q_mul] <;> ring
    rw [this, huv]; rfl
  · rw [comb_smul, smulG_smulG, huv]
    ext <;> simp [smulG]

end OrientationAlgebras
