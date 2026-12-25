import Distinctions.Couplings
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# What two coupled pairs make

`Couplings.lean` lists thirty-two recipes and names what each makes. Here the five closings can be any values.

* **Every recipe makes something, and nothing collapses** (`coupled`, `lift`): four independent parts, `1`, `a`, `b` and `a * b`, with
  nothing more in them than the recipe says.
* **Sizes multiply** (`size_mul`), and exchanging all sides turns the order round (`mirror_mul`).
* **The size is always positive exactly when `s² < 4p` and the twist is below `0`** (`positive_iff`). This is `everyDirectionTurns` in
  `cott-ledger`. Then everything but `0` can be undone (`undone`).
* **Over the real numbers there are three kinds, and the names in `Couplings.lean` are right** (`named`): the quaternions, the two by two
  matrices, and those with a part that is lost in every product with itself.
* Over the fractions that test asks for more than undoing does (`undone_unturned`).
-/

set_option linter.unnecessarySeqFocus false

namespace Distinctions

/-- What `a`, closing to `s` and `p`, and `b`, closing to `t` and `q`, make when `a * b` has sum `r`: `w + x a + y b + z (a b)`. -/
@[ext]
structure Joined {R : Type*} (s p t q r : R) where
  w : R
  x : R
  y : R
  z : R

namespace Joined

section Ring
variable {R : Type*} [CommRing R] {s p t q r : R}

instance : Zero (Joined s p t q r) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Joined s p t q r) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Joined s p t q r) := ⟨fun m n => ⟨m.w + n.w, m.x + n.x, m.y + n.y, m.z + n.z⟩⟩
instance : Neg (Joined s p t q r) := ⟨fun m => ⟨-m.w, -m.x, -m.y, -m.z⟩⟩
instance : SMul R (Joined s p t q r) := ⟨fun c m => ⟨c * m.w, c * m.x, c * m.y, c * m.z⟩⟩
instance : Mul (Joined s p t q r) := ⟨fun m n =>
  ⟨m.w * n.w + (-p * m.x + (r - s * t) * m.y - t * p * m.z) * n.x - q * m.y * n.y - q * (s * m.y + p * m.z) * n.z,
    m.x * n.w + (m.w + s * m.x + t * m.y + r * m.z) * n.x - q * m.z * n.y + q * m.y * n.z,
    m.y * n.w + (s * m.y + p * m.z) * n.x + (m.w + t * m.y) * n.y + (-p * m.x + r * m.y) * n.z,
    m.z * n.w - m.y * n.x + (m.x + t * m.z) * n.y + (m.w + s * m.x + r * m.z) * n.z⟩⟩

variable (m n : Joined s p t q r)

@[simp] theorem zero_w : (0 : Joined s p t q r).w = 0 := rfl
@[simp] theorem zero_x : (0 : Joined s p t q r).x = 0 := rfl
@[simp] theorem zero_y : (0 : Joined s p t q r).y = 0 := rfl
@[simp] theorem zero_z : (0 : Joined s p t q r).z = 0 := rfl
@[simp] theorem one_w : (1 : Joined s p t q r).w = 1 := rfl
@[simp] theorem one_x : (1 : Joined s p t q r).x = 0 := rfl
@[simp] theorem one_y : (1 : Joined s p t q r).y = 0 := rfl
@[simp] theorem one_z : (1 : Joined s p t q r).z = 0 := rfl
@[simp] theorem add_w : (m + n).w = m.w + n.w := rfl
@[simp] theorem add_x : (m + n).x = m.x + n.x := rfl
@[simp] theorem add_y : (m + n).y = m.y + n.y := rfl
@[simp] theorem add_z : (m + n).z = m.z + n.z := rfl
@[simp] theorem neg_w : (-m).w = -m.w := rfl
@[simp] theorem neg_x : (-m).x = -m.x := rfl
@[simp] theorem neg_y : (-m).y = -m.y := rfl
@[simp] theorem neg_z : (-m).z = -m.z := rfl
@[simp] theorem smul_w (c : R) : (c • m).w = c * m.w := rfl
@[simp] theorem smul_x (c : R) : (c • m).x = c * m.x := rfl
@[simp] theorem smul_y (c : R) : (c • m).y = c * m.y := rfl
@[simp] theorem smul_z (c : R) : (c • m).z = c * m.z := rfl
@[simp] theorem mul_w : (m * n).w = m.w * n.w + (-p * m.x + (r - s * t) * m.y - t * p * m.z) * n.x - q * m.y * n.y
    - q * (s * m.y + p * m.z) * n.z := rfl
@[simp] theorem mul_x : (m * n).x = m.x * n.w + (m.w + s * m.x + t * m.y + r * m.z) * n.x - q * m.z * n.y
    + q * m.y * n.z := rfl
@[simp] theorem mul_y : (m * n).y = m.y * n.w + (s * m.y + p * m.z) * n.x + (m.w + t * m.y) * n.y
    + (-p * m.x + r * m.y) * n.z := rfl
@[simp] theorem mul_z : (m * n).z = m.z * n.w - m.y * n.x + (m.x + t * m.z) * n.y + (m.w + s * m.x + r * m.z) * n.z := rfl

instance : Ring (Joined s p t q r) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  natCast n := ⟨n, 0, 0, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast n := ⟨n, 0, 0, 0⟩
  intCast_ofNat n := by ext <;> simp <;> rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    all_goals exact neg_zero.symm

@[simp] theorem sub_w : (m - n).w = m.w - n.w := by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem sub_x : (m - n).x = m.x - n.x := by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem sub_y : (m - n).y = m.y - n.y := by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem sub_z : (m - n).z = m.z - n.z := by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

instance : Module R (Joined s p t q r) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance : Algebra R (Joined s p t q r) :=
  Algebra.ofModule (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)

/-- The first side of each pair. -/
def a : Joined s p t q r := ⟨0, 1, 0, 0⟩
def b : Joined s p t q r := ⟨0, 0, 1, 0⟩

/-- **Every recipe makes something**, over any numbers, and its four parts are independent. -/
theorem coupled (s p t q r : ℤ) : Coupled s p t q r (a : Joined (s : R) p t q r) b := by
  have c : ∀ n : ℤ, n • (1 : Joined (s : R) p t q r) = ⟨n, 0, 0, 0⟩ := fun n => by rw [zsmul_eq_mul, mul_one]; rfl
  constructor <;> rw [c, c] <;> (try rw [c]) <;> ext <;> simp [a, b] <;> ring

/-- **And nothing more than the recipe says**: wherever two values close that way, this maps there. -/
def lift {B : Type*} [Ring B] [Algebra R B] {u v : B} (hu : u * u = s • u - p • 1) (hv : v * v = t • v - q • 1)
    (h : v * u = (r - s * t) • 1 + t • u + s • v - u * v) : Joined s p t q r →ₐ[R] B :=
  AlgHom.ofLinearMap
    { toFun := fun m => m.w • 1 + m.x • u + m.y • v + m.z • (u * v)
      map_add' := fun m n => by simp only [add_w, add_x, add_y, add_z]; module
      map_smul' := fun c m => by simp only [smul_w, smul_x, smul_y, smul_z, RingHom.id_apply]; module }
    (by simp)
    (fun m n => by
      have huv : u * (u * v) = s • (u * v) - p • v := by
        rw [← mul_assoc, hu]; simp only [sub_mul, smul_mul_assoc, one_mul]
      have hvv : u * v * v = t • (u * v) - q • u := by
        rw [mul_assoc, hv]; simp only [mul_sub, mul_smul_comm, mul_one]
      have huu : u * v * u = (r - s * t) • u + t • (s • u - p • 1) + s • (u * v) - (s • (u * v) - p • v) := by
        rw [mul_assoc, h]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one, hu, huv]
      have hvu : v * (u * v) = (r - s * t) • v + t • (u * v) + s • (t • v - q • 1) - (t • (u * v) - q • u) := by
        rw [← mul_assoc, h]; simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hv, hvv]
      have hh : u * v * (u * v) = r • (u * v) - (p * q) • 1 := by
        rw [← mul_assoc, huu]
        simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hv, hvv, smul_sub]
        module
      simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_w, mul_x, mul_y, mul_z, mul_add, add_mul, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, hu, hv, h, huv, hvv, huu, hvu, hh]
      module)

/-! ## Size -/

/-- All sides exchanged. -/
def mirror : Joined s p t q r := ⟨m.w + s * m.x + t * m.y + r * m.z, -m.x, -m.y, -m.z⟩

/-- A value times its mirror. -/
def size : R := m.w ^ 2 + p * m.x ^ 2 + q * m.y ^ 2 + p * q * m.z ^ 2 + s * m.w * m.x + t * m.w * m.y + r * m.w * m.z +
  (s * t - r) * m.x * m.y + t * p * m.x * m.z + s * q * m.y * m.z

theorem mul_mirror : m * mirror m = size m • 1 := by ext <;> simp [mirror, size] <;> ring

theorem mirror_mul_self : mirror m * m = size m • 1 := by ext <;> simp [mirror, size] <;> ring

/-- **Exchanging all sides turns the order round.** -/
theorem mirror_mul : mirror (m * n) = mirror n * mirror m := by ext <;> simp [mirror] <;> ring

/-- **Sizes multiply.** -/
theorem size_mul : size (m * n) = size m * size n := by simp only [size, mul_w, mul_x, mul_y, mul_z]; ring

variable (s p t q r) in
/-- The twist, for any values. -/
def twisting : R := s ^ 2 * q + t ^ 2 * p + r ^ 2 - s * t * r - 4 * p * q

theorem twisting_cast (s p t q r : ℤ) : twisting (s : R) p t q r = (twist s p t q r : ℤ) := by
  simp [twisting, twist]

/-- **The size as squares.** Only the twist and `4p - s²` decide their signs. -/
theorem size_squares : 4 * (4 * p - s ^ 2) * size m = (4 * p - s ^ 2) * (2 * m.w + s * m.x + t * m.y + r * m.z) ^ 2 +
    ((4 * p - s ^ 2) * m.x + (s * t - 2 * r) * m.y + (2 * t * p - s * r) * m.z) ^ 2 +
      -twisting s p t q r * ((2 * m.y + s * m.z) ^ 2 + (4 * p - s ^ 2) * m.z ^ 2) := by
  simp only [size, twisting]; ring

/-- How far `a * b` is from `b * a`. -/
def gap : Joined s p t q r := ⟨-(r - s * t), -t, -s, 2⟩

theorem gap_eq : (gap : Joined s p t q r) = a * b - b * a := by ext <;> simp [gap, a, b] <;> ring

/-- Each pair's sides exchanged, with the order kept. -/
def exchanged : Joined s p t q r := ⟨m.w + s * m.x + t * m.y + s * t * m.z, -m.x - t * m.z, -m.y - s * m.z, m.z⟩

theorem exchanged_sides : exchanged (a : Joined s p t q r) = s • 1 - a ∧ exchanged (b : Joined s p t q r) = t • 1 - b ∧
    exchanged (a * b : Joined s p t q r) = (s • 1 - a) * (t • 1 - b) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [exchanged, a, b]

/-- **Between two of these every value has its sides exchanged and its order kept**, times the twist. -/
theorem gap_around : gap * m * gap = twisting s p t q r • exchanged m := by
  ext <;> simp [gap, exchanged, twisting] <;> ring

end Ring

/-! ## When every size is positive -/

section Field
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {s p t q r : K}

/-- **Every size but that of `0` is positive exactly when `s² < 4p` and the twist is below `0`.** -/
theorem positive_iff : (∀ m : Joined s p t q r, m ≠ 0 → 0 < size m) ↔ s ^ 2 - 4 * p < 0 ∧ twisting s p t q r < 0 := by
  constructor
  · intro h
    have h1 := h ⟨-s, 2, 0, 0⟩ fun e => two_ne_zero (congrArg Joined.x e)
    have d : 0 < 4 * p - s ^ 2 := by simp only [size] at h1; linarith
    have h2 := h ⟨s * (s * t - 2 * r) - t * (4 * p - s ^ 2), -2 * (s * t - 2 * r), 2 * (4 * p - s ^ 2), 0⟩ fun e =>
      (mul_pos two_pos d).ne' (congrArg Joined.y e)
    have e : size (⟨s * (s * t - 2 * r) - t * (4 * p - s ^ 2), -2 * (s * t - 2 * r), 2 * (4 * p - s ^ 2), 0⟩ :
        Joined s p t q r) = 4 * (4 * p - s ^ 2) * -twisting s p t q r := by simp only [size, twisting]; ring
    rw [e] at h2
    have := (mul_pos_iff_of_pos_left (by linarith)).1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ m hm
    have d : 0 < 4 * p - s ^ 2 := by linarith
    have k : 0 < -twisting s p t q r := by linarith
    have e := size_squares m
    by_contra hn
    have hle : 4 * (4 * p - s ^ 2) * size m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hn)
    have n1 : 0 ≤ (4 * p - s ^ 2) * (2 * m.w + s * m.x + t * m.y + r * m.z) ^ 2 := by positivity
    have n2 := sq_nonneg ((4 * p - s ^ 2) * m.x + (s * t - 2 * r) * m.y + (2 * t * p - s * r) * m.z)
    have n3 : 0 ≤ (4 * p - s ^ 2) * m.z ^ 2 := by positivity
    have n4 := sq_nonneg (2 * m.y + s * m.z)
    have n5 := mul_nonneg k.le (add_nonneg n4 n3)
    have z3 : (2 * m.y + s * m.z) ^ 2 + (4 * p - s ^ 2) * m.z ^ 2 = 0 :=
      (mul_eq_zero.1 (by linarith : -twisting s p t q r * ((2 * m.y + s * m.z) ^ 2 + (4 * p - s ^ 2) * m.z ^ 2) = 0)).resolve_left
        k.ne'
    have hz : m.z = 0 := by
      have := (mul_eq_zero.1 (by linarith : (4 * p - s ^ 2) * m.z ^ 2 = 0)).resolve_left d.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hy : m.y = 0 := by
      have := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (2 * m.y + s * m.z) ^ 2 = 0)
      rw [hz] at this; linarith
    have hx : m.x = 0 := by
      have := pow_eq_zero_iff two_ne_zero |>.1
        (by linarith : ((4 * p - s ^ 2) * m.x + (s * t - 2 * r) * m.y + (2 * t * p - s * r) * m.z) ^ 2 = 0)
      rw [hy, hz] at this
      exact (mul_eq_zero.1 (by linarith : (4 * p - s ^ 2) * m.x = 0)).resolve_left d.ne'
    have hw : m.w = 0 := by
      have := (mul_eq_zero.1 (by linarith : (4 * p - s ^ 2) * (2 * m.w + s * m.x + t * m.y + r * m.z) ^ 2 = 0)).resolve_left
        d.ne'
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      rw [hx, hy, hz] at this; linarith
    exact hm (Joined.ext hw hx hy hz)

end Field

/-- **What has a size that is not `0` can be undone**, from either side. -/
theorem undone {K : Type*} [Field K] {s p t q r : K} (m : Joined s p t q r) (h : size m ≠ 0) :
    m * ((size m)⁻¹ • mirror m) = 1 ∧ (size m)⁻¹ • mirror m * m = 1 := by
  rw [mul_smul_comm, smul_mul_assoc, mul_mirror, mirror_mul_self, smul_smul, inv_mul_cancel₀ h, one_smul]
  exact ⟨rfl, rfl⟩

/-! ## The three kinds -/

section Kinds
variable {K B : Type*} [Field K] [Ring B] [Algebra K B]

/-- **Two null pairs whose product closes to `1` hold the two by two matrices.** -/
def matrices {u v : B} (hu : u * u = 0) (hv : v * v = 0) (h : u * v + v * u = 1) : Matrix (Fin 2) (Fin 2) K →ₐ[K] B :=
  AlgHom.ofLinearMap
    { toFun := fun m => m 0 0 • (u * v) + m 0 1 • u + m 1 0 • v + m 1 1 • (v * u)
      map_add' := fun m n => by simp only [Matrix.add_apply]; module
      map_smul' := fun c m => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    (by simpa using h)
    (fun m n => by
      have e : v * u = 1 - u * v := eq_sub_of_add_eq' h
      have h1 : u * (u * v) = 0 := by rw [← mul_assoc, hu, zero_mul]
      have h2 : u * v * v = 0 := by rw [mul_assoc, hv, mul_zero]
      have h3 : u * v * u = u := by rw [mul_assoc, e, mul_sub, mul_one, h1, sub_zero]
      have h4 : v * (u * v) = v := by rw [← mul_assoc, e, sub_mul, one_mul, h2, sub_zero]
      have h5 : u * v * (u * v) = u * v := by rw [← mul_assoc, h3]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, e, mul_add, add_mul, mul_sub, sub_mul,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hu, hv, h1, h2, h3, h4, h5]
      module)

/-- A unit that squares to `1` and turns the sign of another gives two such null pairs. -/
theorem null_pairs (h2 : (2 : K) ≠ 0) {i j : B} {c : K} (hc : c ≠ 0) (hi : i * i = 1) (hj : j * j = c • 1)
    (h : i * j = -(j * i)) : ∃ u v : B, u * u = 0 ∧ v * v = 0 ∧ u * v + v * u = 1 := by
  have e : j * i = -(i * j) := by rw [h, neg_neg]
  have h1 : i * (i * j) = j := by rw [← mul_assoc, hi, one_mul]
  have h3 : j * (i * j) = -(c • i) := by rw [← mul_assoc, e, neg_mul, mul_assoc, hj, mul_smul_comm, mul_one]
  have h4 : i * j * j = c • i := by rw [mul_assoc, hj, mul_smul_comm, mul_one]
  have h5 : i * j * (i * j) = -(c • 1) := by rw [mul_assoc, h3, mul_neg, mul_smul_comm, hi]
  refine ⟨j + i * j, (4 * c)⁻¹ • (j - i * j), ?_, ?_, ?_⟩
  · simp only [mul_add, add_mul, hj, h3, h4, h5]; abel
  · rw [smul_mul_smul_comm]
    simp only [mul_sub, sub_mul, hj, h3, h4, h5]
    rw [show c • (1 : B) - c • i - (-(c • i) - -(c • 1)) = 0 by abel, smul_zero]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    simp only [mul_sub, sub_mul, mul_add, add_mul, hj, h3, h4, h5]
    rw [show c • (1 : B) + c • i - (-(c • i) + -(c • 1)) + (c • 1 - c • i + (-(c • i) - -(c • 1))) = (4 * c) • 1 by module,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hc), one_smul]

end Kinds

section Reals
variable {K : Type*} [Field K] {s p t q r : K}

/-- Twice the first side less its sum. -/
def i₁ : Joined s p t q r := ⟨-s, 2, 0, 0⟩
/-- What is left of the second pair once it is made perpendicular to the first. -/
def j₁ : Joined s p t q r := ⟨-(s ^ 2 - 4 * p) * t + (2 * r - s * t) * s, -2 * (2 * r - s * t), 2 * (s ^ 2 - 4 * p), 0⟩

theorem i₁_sq : (i₁ : Joined s p t q r) * i₁ = (s ^ 2 - 4 * p) • 1 := by ext <;> simp [i₁] <;> ring
theorem j₁_sq : (j₁ : Joined s p t q r) * j₁ = (-4 * (s ^ 2 - 4 * p) * twisting s p t q r) • 1 := by
  ext <;> simp [j₁, twisting] <;> ring
theorem i₁_j₁ : (i₁ : Joined s p t q r) * j₁ = -(j₁ * i₁) := by ext <;> simp [i₁, j₁] <;> ring

def parts : Joined s p t q r ≃ₗ[K] (Fin 4 → K) where
  toFun m := ![m.w, m.x, m.y, m.z]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv _ := rfl
  right_inv f := by funext k; fin_cases k <;> rfl
  map_add' _ _ := by funext k; fin_cases k <;> rfl
  map_smul' _ _ := by funext k; fin_cases k <;> rfl

instance : FiniteDimensional K (Joined s p t q r) := Module.Finite.equiv parts.symm

theorem four_parts : Module.finrank K (Joined s p t q r) = 4 := by rw [parts.finrank_eq]; simp

instance : Nontrivial (Joined s p t q r) := ⟨0, 1, fun h => zero_ne_one (congrArg Joined.w h)⟩

/-- What maps in without loss, and has four parts, is all of it. -/
noncomputable def whole {C : Type*} [Ring C] [IsSimpleRing C] [Algebra K C] [FiniteDimensional K C] (hC : Module.finrank K C = 4)
    (f : C →ₐ[K] Joined s p t q r) : Joined s p t q r ≃ₐ[K] C :=
  (AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by rw [hC, four_parts])).1
      f.toRingHom.injective⟩).symm

end Reals

open Quaternion

variable {s p t q r : ℝ}

/-- **Every direction turns: the quaternions.** -/
theorem quaternions_of (h1 : s ^ 2 - 4 * p < 0) (h2 : twisting s p t q r < 0) : Nonempty (Joined s p t q r ≃ₐ[ℝ] ℍ[ℝ]) := by
  set d := s ^ 2 - 4 * p with hd
  have e : 0 < 4 * d * twisting s p t q r := by nlinarith [mul_pos_of_neg_of_neg h1 h2]
  have q1 : (√(-d))⁻¹ * (√(-d))⁻¹ * d = -1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith), inv_neg, neg_mul, inv_mul_cancel₀ h1.ne]
  have q2 : (√(4 * d * twisting s p t q r))⁻¹ * (√(4 * d * twisting s p t q r))⁻¹ * (-4 * d * twisting s p t q r) = -1 := by
    rw [← mul_inv, Real.mul_self_sqrt e.le, show -4 * d * twisting s p t q r = -(4 * d * twisting s p t q r) by ring, mul_neg,
      inv_mul_cancel₀ e.ne']
  let B : QuaternionAlgebra.Basis (Joined s p t q r) (-1 : ℝ) 0 (-1) :=
    { i := (√(-d))⁻¹ • i₁
      j := (√(4 * d * twisting s p t q r))⁻¹ • j₁
      k := (√(-d))⁻¹ • i₁ * (√(4 * d * twisting s p t q r))⁻¹ • j₁
      i_mul_i := by rw [smul_mul_smul_comm, i₁_sq, smul_smul, q1, zero_smul, add_zero]
      j_mul_j := by rw [smul_mul_smul_comm, j₁_sq, smul_smul, q2]
      i_mul_j := rfl
      j_mul_i := by
        rw [smul_mul_smul_comm, smul_mul_smul_comm, i₁_j₁, zero_smul, zero_sub, smul_neg, neg_neg, mul_comm] }
  exact ⟨whole Quaternion.finrank_eq_four B.liftHom⟩

/-- **A twist that is not `0`, and some direction that does not turn: the two by two matrices.** -/
theorem matrices_of (h1 : ¬ (s ^ 2 - 4 * p < 0 ∧ twisting s p t q r < 0)) (h2 : twisting s p t q r ≠ 0) :
    Nonempty (Joined s p t q r ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  have pairs : ∃ u v : Joined s p t q r, u * u = 0 ∧ v * v = 0 ∧ u * v + v * u = 1 := by
    rcases lt_trichotomy (s ^ 2 - 4 * p) 0 with hd | hd | hd
    · have ht : 0 < twisting s p t q r := lt_of_le_of_ne (not_lt.1 fun h => h1 ⟨hd, h⟩) h2.symm
      have e : 0 < -4 * (s ^ 2 - 4 * p) * twisting s p t q r := mul_pos (by linarith) ht
      refine null_pairs (K := ℝ) two_ne_zero (i := (√(-4 * (s ^ 2 - 4 * p) * twisting s p t q r))⁻¹ • j₁) (j := i₁)
        hd.ne ?_ i₁_sq ?_
      · rw [smul_mul_smul_comm, j₁_sq, smul_smul, ← mul_inv, Real.mul_self_sqrt e.le, inv_mul_cancel₀ e.ne', one_smul]
      · rw [smul_mul_assoc, mul_smul_comm, i₁_j₁, smul_neg, neg_neg]
    · have e : (2 * r - s * t) ^ 2 = 4 * twisting s p t q r := by
        simp only [twisting]; linear_combination (t ^ 2 - 4 * q) * hd
      have h0 : 2 * r - s * t ≠ 0 := fun h => h2 (by rw [h] at e; linarith)
      set c := 2 * r - s * t with hc
      have hp : p = s ^ 2 / 4 := by linarith
      have hr : r = (c + s * t) / 2 := by linarith
      refine ⟨i₁, (2 * c)⁻¹ • ((⟨-t, 0, 2, 0⟩ : Joined s p t q r) + (-(t ^ 2 - 4 * q) / (2 * c)) • i₁), ?_, ?_, ?_⟩
      · rw [i₁_sq, hd, zero_smul]
      · rw [smul_mul_smul_comm]
        refine smul_eq_zero_of_right _ ?_
        ext <;> simp [i₁] <;> field_simp <;> (try rw [hp]) <;> (try rw [hr]) <;> ring
      · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
        ext <;> simp [i₁] <;> field_simp <;> (try rw [hp]) <;> (try rw [hr]) <;> ring
    · have e : (√(s ^ 2 - 4 * p))⁻¹ * (√(s ^ 2 - 4 * p))⁻¹ * (s ^ 2 - 4 * p) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']
      refine null_pairs (K := ℝ) two_ne_zero (i := (√(s ^ 2 - 4 * p))⁻¹ • i₁) (j := j₁)
        (c := -4 * (s ^ 2 - 4 * p) * twisting s p t q r) (mul_ne_zero (by linarith) h2) ?_ j₁_sq ?_
      · rw [smul_mul_smul_comm, i₁_sq, smul_smul, e, one_smul]
      · rw [smul_mul_assoc, mul_smul_comm, i₁_j₁, smul_neg]
  obtain ⟨u, v, hu, hv, h⟩ := pairs
  exact ⟨whole (by simp [Module.finrank_matrix]) (matrices hu hv h)⟩

/-- Something that is not `0` and is lost between any two of itself. -/
def Loses (C : Type*) [Ring C] : Prop := ∃ g : C, g ≠ 0 ∧ ∀ x, g * x * g = 0

/-- **A twist of `0`: how far `a * b` is from `b * a` is such a part.** -/
theorem loses_of (h : twisting s p t q r = 0) : Loses (Joined s p t q r) :=
  ⟨gap, fun e => two_ne_zero (congrArg Joined.z e), fun x => by rw [gap_around, h, zero_smul]⟩

theorem Loses.map {C D : Type*} [Ring C] [Ring D] (f : C ≃+* D) (h : Loses C) : Loses D := by
  obtain ⟨g, h0, hg⟩ := h
  refine ⟨f g, fun e => h0 (f.map_eq_zero_iff.1 e), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective x
  rw [← map_mul, ← map_mul, hg, map_zero]

theorem quaternions_keep : ¬ Loses ℍ[ℝ] := fun ⟨g, h0, hg⟩ => h0 (by simpa using hg 1)

theorem matrices_keep : ¬ Loses (Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨g, h0, hg⟩
  refine h0 (Matrix.ext fun i j => ?_)
  have := congrFun (congrFun (hg (Matrix.single j i 1)) i) j
  simpa [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and] using this

/-- The first two kinds are not the same one: matrices have a null value and quaternions do not. -/
theorem kinds_differ : IsEmpty (ℍ[ℝ] ≃+* Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun f => ?_⟩
  have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : f.symm !![0, 1; 0, 0] = 0 := by
    have := congrArg f.symm h
    rw [map_mul, map_zero] at this
    exact mul_self_eq_zero.1 this
  have := congrFun (congrFun (f.symm.map_eq_zero_iff.1 h0) 0) 1
  simp at this

/-- **The names in `Couplings.lean` are right**, for every recipe of whole numbers and not only the thirty-two. Over the real numbers it makes
the quaternions, the two by two matrices, or something with a part that is lost, and `Four.of` says which. -/
theorem named (s p t q r : ℤ) :
    (Coupled.Four.of s p t q r = .quaternions ↔ Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] ℍ[ℝ])) ∧
    (Coupled.Four.of s p t q r = .matrices ↔ Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (Coupled.Four.of s p t q r = .degenerate ↔ Loses (Joined (s : ℝ) p t q r)) := by
  have hT := twisting_cast (R := ℝ) s p t q r
  have z : twist s p t q r = 0 ↔ twisting (s : ℝ) p t q r = 0 := by rw [hT, Int.cast_eq_zero]
  have n : (s ^ 2 - 4 * p < 0 ∧ twist s p t q r < 0) ↔ ((s : ℝ) ^ 2 - 4 * p < 0 ∧ twisting (s : ℝ) p t q r < 0) := by
    rw [hT]; exact_mod_cast Iff.rfl
  have notQM : ∀ _ : Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] ℍ[ℝ]),
      ¬ Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
    fun ⟨f⟩ ⟨g⟩ => kinds_differ.false (f.symm.trans g).toRingEquiv
  have notQL : ∀ _ : Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] ℍ[ℝ]), ¬ Loses (Joined (s : ℝ) p t q r) :=
    fun ⟨f⟩ h => quaternions_keep (h.map f.toRingEquiv)
  have notML : ∀ _ : Nonempty (Joined (s : ℝ) p t q r ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ), ¬ Loses (Joined (s : ℝ) p t q r) :=
    fun ⟨f⟩ h => matrices_keep (h.map f.toRingEquiv)
  unfold Coupled.Four.of
  by_cases h0 : twist s p t q r = 0
  · have L := loses_of (z.1 h0)
    simp only [h0, if_true, reduceCtorEq, false_iff, true_iff]
    exact ⟨fun h => notQL h L, fun h => notML h L, L⟩
  · by_cases h1 : s ^ 2 - 4 * p < 0 ∧ twist s p t q r < 0
    · have Q := quaternions_of (n.1 h1).1 (n.1 h1).2
      rw [if_neg h0, if_pos h1]
      simp only [reduceCtorEq, false_iff, true_iff]
      exact ⟨Q, notQM Q, notQL Q⟩
    · have M := matrices_of (fun h => h1 (n.2 h)) fun h => h0 (z.2 h)
      rw [if_neg h0, if_neg h1]
      simp only [reduceCtorEq, false_iff, true_iff]
      exact ⟨fun h => notQM h M, M, notML M⟩

/-! ## Over the fractions -/

theorem three_divides {x y : ℤ} (h : (3 : ℤ) ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have := this x y (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) 3).2 h; push_cast at this; exact this)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 this.1, (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 this.2⟩

/-- No whole numbers but `0` balance here, since any that did could be divided by `3` for ever. -/
theorem never_balances : ∀ (k : ℕ) (w x y z : ℤ), w.natAbs + x.natAbs + y.natAbs + z.natAbs ≤ k →
    w ^ 2 - 2 * x ^ 2 - 3 * y ^ 2 + 6 * z ^ 2 = 0 → w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  intro k
  induction k with
  | zero => intro w x y z h _; omega
  | succ k ih =>
    intro w x y z hk h
    obtain ⟨⟨w', rfl⟩, ⟨x', rfl⟩⟩ := three_divides (x := w) (y := x) ⟨x ^ 2 + y ^ 2 - 2 * z ^ 2, by linear_combination h⟩
    have h' : 3 * w' ^ 2 - 6 * x' ^ 2 - y ^ 2 + 2 * z ^ 2 = 0 := by nlinarith
    obtain ⟨⟨y', rfl⟩, ⟨z', rfl⟩⟩ := three_divides (x := y) (y := z)
      ⟨w' ^ 2 - 2 * x' ^ 2 + z ^ 2, by linear_combination -h'⟩
    by_cases h0 : w' = 0 ∧ x' = 0 ∧ y' = 0 ∧ z' = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0; simp
    · have := ih w' x' y' z' (by omega) (by nlinarith)
      exact absurd this h0

/-- **Over the fractions everything can be undone in some recipes where not every direction turns.** Take `a * a = 2`, `b * b = 3` and
`a * b = -(b * a)`. Over the real numbers this makes matrices, where much cannot be undone. In fractions only `0` has size `0`. -/
theorem undone_unturned : Coupled.Four.of 0 (-2) 0 (-3) 0 = .matrices ∧
    ∀ m : Joined (0 : ℚ) (-2) 0 (-3) 0, m ≠ 0 → ∃ n, m * n = 1 ∧ n * m = 1 := by
  refine ⟨by decide, fun m hm => ⟨_, undone m fun h => hm ?_⟩⟩
  obtain ⟨w, x, y, z⟩ := m
  let D : ℤ := w.den * x.den * y.den * z.den
  have hD : (D : ℚ) ≠ 0 := by
    have := w.den_nz; have := x.den_nz; have := y.den_nz; have := z.den_nz
    simp only [D]; push_cast; positivity
  have c : ∀ u : ℚ, ∀ k : ℤ, u * (u.den * k : ℚ) = (u.num * k : ℤ) := fun u k => by
    rw [← mul_assoc, Rat.mul_den_eq_num]; push_cast; rfl
  have cw : w * D = (w.num * (x.den * y.den * z.den) : ℤ) := by rw [← c]; simp only [D]; push_cast; ring
  have cx : x * D = (x.num * (w.den * y.den * z.den) : ℤ) := by rw [← c]; simp only [D]; push_cast; ring
  have cy : y * D = (y.num * (w.den * x.den * z.den) : ℤ) := by rw [← c]; simp only [D]; push_cast; ring
  have cz : z * D = (z.num * (w.den * x.den * y.den) : ℤ) := by rw [← c]; simp only [D]; push_cast; ring
  have e : (w * D) ^ 2 - 2 * (x * D) ^ 2 - 3 * (y * D) ^ 2 + 6 * (z * D) ^ 2 = 0 := by
    simp only [size] at h; linear_combination (D : ℚ) ^ 2 * h
  rw [cw, cx, cy, cz] at e
  obtain ⟨h1, h2, h3, h4⟩ := never_balances _ (w.num * (x.den * y.den * z.den)) (x.num * (w.den * y.den * z.den))
    (y.num * (w.den * x.den * z.den)) (z.num * (w.den * x.den * y.den)) le_rfl (by exact_mod_cast e)
  rw [h1, Int.cast_zero] at cw
  rw [h2, Int.cast_zero] at cx
  rw [h3, Int.cast_zero] at cy
  rw [h4, Int.cast_zero] at cz
  exact Joined.ext ((mul_eq_zero.1 cw).resolve_right hD) ((mul_eq_zero.1 cx).resolve_right hD)
    ((mul_eq_zero.1 cy).resolve_right hD) ((mul_eq_zero.1 cz).resolve_right hD)

end Joined

end Distinctions
