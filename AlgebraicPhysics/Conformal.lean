import AlgebraicPhysics.MotionClass
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Tessarines and a null pair: the conformal algebra Cl(4,1)

Space's three directions `e₁ e₂ e₃` (square `+1`) and two more, `e₊` (square `+1`) and `e₋` (square `−1`), all
anticommuting: the relations of Cl(4,1), stated in **any ring** (`CGA`). Every theorem here follows from those
fifteen relations alone, so it holds in the Clifford algebra itself (`model`, which is nontrivial) and in every
other representation. The null pair is `n = e₋ + e₊` and `n̄ = e₋ − e₊`.

## The tessarines inside

* The tessarine units are `i = I₅ = e₁e₂e₃e₊e₋`, `j = E = e₊e₋` and `k = I₃ = e₁e₂e₃` (`E_sq`, `I3_sq`, `I5_sq`,
  `I3_mul_E`, `E_mul_I3`), with `i` central (`I5_comm_*`). The repo's tessarines map in as a ring map
  (`ofTess_mul`, `ofTess_one`).
* **`j` is made of the null pair**: `n̄ n = −2(1 + j)` and `n n̄ = −2(1 − j)` (`nb_mul_n`, `n_mul_nb`), so the
  tessarine idempotents `(1 ± j)/2` are `−n̄n/4` and `−nn̄/4`; the anticommutator of the pair is the scalar
  (`n_nb_anticomm`) and the commutator is `4j` (`n_nb_comm`). Each null is invisible to itself (`n_sq`, `nb_sq`).
* **The null pair moves between the tessarine halves**: `j n = −n`, `n j = n`, `j n̄ = n̄`, `n̄ j = −n̄`
  (`E_mul_n`, …). With the idempotents on the diagonal and `n`, `n̄` off it, the null pair's algebra is 2 × 2
  matrices: hyperbolic numbers plus the null pair.
* **Space commutes with all of it**: `j` commutes with `e₁ e₂ e₃` (`E_comm_e*`), and the rotation bivectors commute
  with `j`, `n`, `n̄` and `i` (`b12_comm_*`, …), so Cl(4,1) is the quaternion rotors times (tessarines + null pair).
  The other tensor split, Cl(3,0) ⊗ Cl(1,1), is `fᵢ = eᵢ j`: they commute with `e₊`, `e₋`, square to `1`,
  anticommute, and multiply to `i` (`f*_comm_*`, `f_sq`, `f_anticomm`, `f123`).

## Points with the quotient deferred

A point `p/q` of space, `p ∈ ℤ³`, is `X = q² n̄ + 2q p + |p|² n` (`point`), integer and quadratic in the pair.

* It is null (`point_null`), and two points compare by the symmetric product
  `X Y + Y X = −4 |r p − q s|²` (`point_inner`): the squared distance at the common scale `q r`.
* **Translation is unquotiented addition**: `T = 2s − t n` has `T T̃ = 4s²` (`transl_rev`) and moves `p/q` to
  `p/q + t/s = (s p + q t)/(q s)`, with the pair kept as written (`transl_point`).
* **Dilation is `j`**: `D = (a + b) + (a − b) j`, twice `a(1 + j)/2 + b(1 − j)/2`, has `D D̃ = 4ab`
  (`dil_rev`) and scales by `b/a` (`dil_point`), with no square root.
* Rotations commute with `n` and `n̄`: they fix the origin and infinity.

## The Dirac reading

`γ⁰ = e₊`, `γᵏ = eₖ e₊` satisfy the Minkowski Clifford relation (`gamma_sq`, `gamma_anticomm`), each anticommutes
with `j` (`gamma_anticomm_E`), and `i γ⁰γ¹γ²γ³ = −j` (`gamma5`), the sign of `Clifford.gamma5`: the tessarine `j`
is the chirality, as in `Clifford.lean`. The null pair is the time direction split by chirality:
`n = γ⁰(1 + j)`, `n̄ = −γ⁰(1 − j)` (`n_eq_gamma`, `nb_eq_gamma`).
-/

namespace AlgebraicPhysics.Conformal

/-- The relations of Cl(4,1) in a ring: five anticommuting generators, `e₋` of square `−1`, the rest `+1`. -/
structure CGA (A : Type*) [Ring A] where
  e1 : A
  e2 : A
  e3 : A
  ep : A
  em : A
  e1_sq : e1 * e1 = 1
  e2_sq : e2 * e2 = 1
  e3_sq : e3 * e3 = 1
  ep_sq : ep * ep = 1
  em_sq : em * em = -1
  e21 : e2 * e1 = -(e1 * e2)
  e31 : e3 * e1 = -(e1 * e3)
  e32 : e3 * e2 = -(e2 * e3)
  ep1 : ep * e1 = -(e1 * ep)
  ep2 : ep * e2 = -(e2 * ep)
  ep3 : ep * e3 = -(e3 * ep)
  em1 : em * e1 = -(e1 * em)
  em2 : em * e2 = -(e2 * em)
  em3 : em * e3 = -(e3 * em)
  emp : em * ep = -(ep * em)

namespace CGA

variable {A : Type*} [Ring A] (G : CGA A)

/-! ## Normal ordering

Each relation also in the form `b * (a * x)`, so `simp` can sort right-associated words. -/

theorem e1_sq' (x : A) : G.e1 * (G.e1 * x) = x := by rw [← mul_assoc, G.e1_sq, one_mul]
theorem e2_sq' (x : A) : G.e2 * (G.e2 * x) = x := by rw [← mul_assoc, G.e2_sq, one_mul]
theorem e3_sq' (x : A) : G.e3 * (G.e3 * x) = x := by rw [← mul_assoc, G.e3_sq, one_mul]
theorem ep_sq' (x : A) : G.ep * (G.ep * x) = x := by rw [← mul_assoc, G.ep_sq, one_mul]
theorem em_sq' (x : A) : G.em * (G.em * x) = -x := by rw [← mul_assoc, G.em_sq, neg_one_mul]
theorem e21' (x : A) : G.e2 * (G.e1 * x) = -(G.e1 * (G.e2 * x)) := by
  rw [← mul_assoc, G.e21, neg_mul, mul_assoc]
theorem e31' (x : A) : G.e3 * (G.e1 * x) = -(G.e1 * (G.e3 * x)) := by
  rw [← mul_assoc, G.e31, neg_mul, mul_assoc]
theorem e32' (x : A) : G.e3 * (G.e2 * x) = -(G.e2 * (G.e3 * x)) := by
  rw [← mul_assoc, G.e32, neg_mul, mul_assoc]
theorem ep1' (x : A) : G.ep * (G.e1 * x) = -(G.e1 * (G.ep * x)) := by
  rw [← mul_assoc, G.ep1, neg_mul, mul_assoc]
theorem ep2' (x : A) : G.ep * (G.e2 * x) = -(G.e2 * (G.ep * x)) := by
  rw [← mul_assoc, G.ep2, neg_mul, mul_assoc]
theorem ep3' (x : A) : G.ep * (G.e3 * x) = -(G.e3 * (G.ep * x)) := by
  rw [← mul_assoc, G.ep3, neg_mul, mul_assoc]
theorem em1' (x : A) : G.em * (G.e1 * x) = -(G.e1 * (G.em * x)) := by
  rw [← mul_assoc, G.em1, neg_mul, mul_assoc]
theorem em2' (x : A) : G.em * (G.e2 * x) = -(G.e2 * (G.em * x)) := by
  rw [← mul_assoc, G.em2, neg_mul, mul_assoc]
theorem em3' (x : A) : G.em * (G.e3 * x) = -(G.e3 * (G.em * x)) := by
  rw [← mul_assoc, G.em3, neg_mul, mul_assoc]
theorem emp' (x : A) : G.em * (G.ep * x) = -(G.ep * (G.em * x)) := by
  rw [← mul_assoc, G.emp, neg_mul, mul_assoc]

/-- Expand, pull integer scalars out, associate to the right and sort every word. -/
macro "cga_sort" : tactic => `(tactic| simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
  neg_neg, mul_assoc, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul,
  CGA.e1_sq, CGA.e2_sq, CGA.e3_sq, CGA.ep_sq, CGA.em_sq, CGA.e1_sq', CGA.e2_sq', CGA.e3_sq', CGA.ep_sq',
  CGA.em_sq', CGA.e21, CGA.e31, CGA.e32, CGA.ep1, CGA.ep2, CGA.ep3, CGA.em1, CGA.em2, CGA.em3, CGA.emp,
  CGA.e21', CGA.e31', CGA.e32', CGA.ep1', CGA.ep2', CGA.ep3', CGA.em1', CGA.em2', CGA.em3', CGA.emp'])

/-! ## The named elements -/

/-- `j = e₊e₋`, the null pair's plane. -/
def E : A := G.ep * G.em
/-- `k = e₁e₂e₃`, space's pseudoscalar. -/
def I3 : A := G.e1 * (G.e2 * G.e3)
/-- `i = e₁e₂e₃e₊e₋`, the whole pseudoscalar. -/
def I5 : A := G.e1 * (G.e2 * (G.e3 * (G.ep * G.em)))
/-- The null vector `n = e₋ + e₊` (infinity). -/
def n : A := G.em + G.ep
/-- The null vector `n̄ = e₋ − e₊` (the origin, twice). -/
def nb : A := G.em - G.ep

/-! ## The tessarines -/

theorem E_sq : G.E * G.E = 1 := by simp only [E]; cga_sort
theorem I3_sq : G.I3 * G.I3 = -1 := by simp only [I3]; cga_sort
theorem I5_sq : G.I5 * G.I5 = -1 := by simp only [I5]; cga_sort
theorem I3_mul_E : G.I3 * G.E = G.I5 := by simp only [I3, E, I5]; cga_sort
theorem E_mul_I3 : G.E * G.I3 = G.I5 := by simp only [I3, E, I5]; cga_sort

theorem I5_comm_e1 : G.I5 * G.e1 = G.e1 * G.I5 := by simp only [I5]; cga_sort
theorem I5_comm_e2 : G.I5 * G.e2 = G.e2 * G.I5 := by simp only [I5]; cga_sort
theorem I5_comm_e3 : G.I5 * G.e3 = G.e3 * G.I5 := by simp only [I5]; cga_sort
theorem I5_comm_ep : G.I5 * G.ep = G.ep * G.I5 := by simp only [I5]; cga_sort
theorem I5_comm_em : G.I5 * G.em = G.em * G.I5 := by simp only [I5]; cga_sort

theorem I5_I3 : G.I5 * G.I3 = -G.E := by simp only [I5, I3, E]; cga_sort
theorem I3_I5 : G.I3 * G.I5 = -G.E := by simp only [I5, I3, E]; cga_sort
theorem I5_E : G.I5 * G.E = G.I3 := by simp only [I5, I3, E]; cga_sort
theorem E_I5 : G.E * G.I5 = G.I3 := by simp only [I5, I3, E]; cga_sort

/-- The repo's tessarine `u + v·j`, `u, v` Gaussian, sent to `Re u + Im u·i + (Re v + Im v·i)·j`. -/
def ofTess (x : Motion.Tess) : A :=
  x.u.re • (1 : A) + x.u.im • G.I5 + x.v.re • G.E + x.v.im • G.I3

theorem ofTess_one : G.ofTess Motion.Tess.one = 1 := by
  simp [ofTess, Motion.Tess.one]

/-- **The tessarines are a subalgebra**: `ofTess` turns tessarine multiplication into the geometric product. -/
theorem ofTess_mul (x y : Motion.Tess) : G.ofTess (Motion.Tess.mul x y) = G.ofTess x * G.ofTess y := by
  simp only [ofTess, Motion.Tess.mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul, mul_one,
    G.E_sq, G.I3_sq, G.I5_sq, G.I3_mul_E, G.E_mul_I3, G.I5_I3, G.I3_I5, G.I5_E, G.E_I5]
  module

/-! ## The null pair -/

theorem n_sq : G.n * G.n = 0 := by simp only [n]; cga_sort; abel
theorem nb_sq : G.nb * G.nb = 0 := by simp only [nb]; cga_sort; abel
/-- `n̄ n = −2(1 + j)`: the idempotent `(1 + j)/2` is `−n̄n/4`. -/
theorem nb_mul_n : G.nb * G.n = (-2 : ℤ) • (1 + G.E) := by simp only [n, nb, E]; cga_sort; module
/-- `n n̄ = −2(1 − j)`: the idempotent `(1 − j)/2` is `−nn̄/4`. -/
theorem n_mul_nb : G.n * G.nb = (-2 : ℤ) • (1 - G.E) := by simp only [n, nb, E]; cga_sort; module
/-- The pair's anticommutator is the scalar. -/
theorem n_nb_anticomm : G.n * G.nb + G.nb * G.n = (-4 : ℤ) • (1 : A) := by
  rw [G.nb_mul_n, G.n_mul_nb]; module
/-- **`j` is the pair's commutator**, over four. -/
theorem n_nb_comm : G.n * G.nb - G.nb * G.n = (4 : ℤ) • G.E := by
  rw [G.nb_mul_n, G.n_mul_nb]; module

theorem E_mul_n : G.E * G.n = -G.n := by simp only [n, E]; cga_sort; abel
theorem n_mul_E : G.n * G.E = G.n := by simp only [n, E]; cga_sort; abel
theorem E_mul_nb : G.E * G.nb = G.nb := by simp only [nb, E]; cga_sort; abel
theorem nb_mul_E : G.nb * G.E = -G.nb := by simp only [nb, E]; cga_sort; abel

/-- `k = I₃` anticommutes with the null pair, while `i = I₅` commutes with it. -/
theorem I3_anticomm_n : G.I3 * G.n = -(G.n * G.I3) := by simp only [n, I3]; cga_sort; abel
theorem I3_anticomm_nb : G.I3 * G.nb = -(G.nb * G.I3) := by simp only [nb, I3]; cga_sort; abel

/-! ## Space commutes with `j`, and the rotors with the null pair -/

theorem E_comm_e1 : G.E * G.e1 = G.e1 * G.E := by simp only [E]; cga_sort
theorem E_comm_e2 : G.E * G.e2 = G.e2 * G.E := by simp only [E]; cga_sort
theorem E_comm_e3 : G.E * G.e3 = G.e3 * G.E := by simp only [E]; cga_sort

theorem b12_comm_n : (G.e1 * G.e2) * G.n = G.n * (G.e1 * G.e2) := by simp only [n]; cga_sort
theorem b23_comm_n : (G.e2 * G.e3) * G.n = G.n * (G.e2 * G.e3) := by simp only [n]; cga_sort
theorem b13_comm_n : (G.e1 * G.e3) * G.n = G.n * (G.e1 * G.e3) := by simp only [n]; cga_sort
theorem b12_comm_nb : (G.e1 * G.e2) * G.nb = G.nb * (G.e1 * G.e2) := by simp only [nb]; cga_sort
theorem b23_comm_nb : (G.e2 * G.e3) * G.nb = G.nb * (G.e2 * G.e3) := by simp only [nb]; cga_sort
theorem b13_comm_nb : (G.e1 * G.e3) * G.nb = G.nb * (G.e1 * G.e3) := by simp only [nb]; cga_sort
theorem b12_comm_I3 : (G.e1 * G.e2) * G.I3 = G.I3 * (G.e1 * G.e2) := by simp only [I3]; cga_sort
theorem b23_comm_I3 : (G.e2 * G.e3) * G.I3 = G.I3 * (G.e2 * G.e3) := by simp only [I3]; cga_sort
theorem b13_comm_I3 : (G.e1 * G.e3) * G.I3 = G.I3 * (G.e1 * G.e3) := by simp only [I3]; cga_sort

/-- The other split: `fᵢ = eᵢ j` generate a Cl(3,0) that commutes with `e₊` and `e₋`. -/
def f1 : A := G.e1 * G.E
def f2 : A := G.e2 * G.E
def f3 : A := G.e3 * G.E

theorem f_comm_ep : G.f1 * G.ep = G.ep * G.f1 ∧ G.f2 * G.ep = G.ep * G.f2 ∧ G.f3 * G.ep = G.ep * G.f3 := by
  simp only [f1, f2, f3, E]; refine ⟨?_, ?_, ?_⟩ <;> cga_sort
theorem f_comm_em : G.f1 * G.em = G.em * G.f1 ∧ G.f2 * G.em = G.em * G.f2 ∧ G.f3 * G.em = G.em * G.f3 := by
  simp only [f1, f2, f3, E]; refine ⟨?_, ?_, ?_⟩ <;> cga_sort
theorem f_sq : G.f1 * G.f1 = 1 ∧ G.f2 * G.f2 = 1 ∧ G.f3 * G.f3 = 1 := by
  simp only [f1, f2, f3, E]; refine ⟨?_, ?_, ?_⟩ <;> cga_sort
theorem f_anticomm : G.f2 * G.f1 = -(G.f1 * G.f2) ∧ G.f3 * G.f1 = -(G.f1 * G.f3) ∧
    G.f3 * G.f2 = -(G.f2 * G.f3) := by
  simp only [f1, f2, f3, E]; refine ⟨?_, ?_, ?_⟩ <;> cga_sort
/-- The pseudoscalar of the commuting Cl(3,0) is the central `i`. -/
theorem f123 : G.f1 * (G.f2 * G.f3) = G.I5 := by simp only [f1, f2, f3, E, I5]; cga_sort

/-! ## Points with the quotient deferred -/

/-- The integer vector `a e₁ + b e₂ + c e₃`. -/
def vec (a b c : ℤ) : A := a • G.e1 + b • G.e2 + c • G.e3

/-- The point `(p₁, p₂, p₃)/q`: `q² n̄ + 2q p + |p|² n`. -/
def point (p1 p2 p3 q : ℤ) : A :=
  (q * q) • G.nb + (2 * q) • G.vec p1 p2 p3 + (p1 * p1 + p2 * p2 + p3 * p3) • G.n

/-- Every point is null. -/
theorem point_null (p1 p2 p3 q : ℤ) : G.point p1 p2 p3 q * G.point p1 p2 p3 q = 0 := by
  simp only [point, vec, n, nb]; cga_sort; module

/-- **Two points compare by their squared distance at the common scale**: `XY + YX = −4|rp − qs|²`. -/
theorem point_inner (p1 p2 p3 q s1 s2 s3 r : ℤ) :
    G.point p1 p2 p3 q * G.point s1 s2 s3 r + G.point s1 s2 s3 r * G.point p1 p2 p3 q =
      (-4 * ((r * p1 - q * s1) ^ 2 + (r * p2 - q * s2) ^ 2 + (r * p3 - q * s3) ^ 2)) • (1 : A) := by
  simp only [point, vec, n, nb]; cga_sort; module

/-- The translator by `t/s`, and its reverse. -/
def transl (s t1 t2 t3 : ℤ) : A := (2 * s) • (1 : A) - G.vec t1 t2 t3 * G.n
def translRev (s t1 t2 t3 : ℤ) : A := (2 * s) • (1 : A) + G.vec t1 t2 t3 * G.n

theorem transl_rev (s t1 t2 t3 : ℤ) : G.transl s t1 t2 t3 * G.translRev s t1 t2 t3 = (4 * s * s) • (1 : A) := by
  simp only [transl, translRev, vec, n]; cga_sort; module

/-- **Translation is unquotiented addition**: `p/q` goes to `(s p + q t)/(q s)`, at four times the scale. -/
theorem transl_point (s t1 t2 t3 p1 p2 p3 q : ℤ) :
    G.transl s t1 t2 t3 * G.point p1 p2 p3 q * G.translRev s t1 t2 t3 =
      (4 : ℤ) • G.point (s * p1 + q * t1) (s * p2 + q * t2) (s * p3 + q * t3) (q * s) := by
  simp only [transl, translRev, point, vec, n, nb]; cga_sort; module

/-- The dilator `(a + b) + (a − b) j`, and its reverse. -/
def dil (a b : ℤ) : A := (a + b) • (1 : A) + (a - b) • G.E
def dilRev (a b : ℤ) : A := (a + b) • (1 : A) - (a - b) • G.E

theorem dil_rev (a b : ℤ) : G.dil a b * G.dilRev a b = (4 * a * b) • (1 : A) := by
  simp only [dil, dilRev, E]; cga_sort; module

/-- **Dilation is `j`**: the dilator scales every point by `b/a`, with no square root. -/
theorem dil_point (a b p1 p2 p3 q : ℤ) :
    G.dil a b * G.point p1 p2 p3 q * G.dilRev a b = (4 : ℤ) • G.point (b * p1) (b * p2) (b * p3) (a * q) := by
  simp only [dil, dilRev, point, vec, n, nb, E]; cga_sort; module

/-! ## The Dirac reading -/

def g0 : A := G.ep
def g1 : A := G.e1 * G.ep
def g2 : A := G.e2 * G.ep
def g3 : A := G.e3 * G.ep

theorem gamma_sq : G.g0 * G.g0 = 1 ∧ G.g1 * G.g1 = -1 ∧ G.g2 * G.g2 = -1 ∧ G.g3 * G.g3 = -1 := by
  simp only [g0, g1, g2, g3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> cga_sort

theorem gamma_anticomm : G.g1 * G.g0 = -(G.g0 * G.g1) ∧ G.g2 * G.g0 = -(G.g0 * G.g2) ∧
    G.g3 * G.g0 = -(G.g0 * G.g3) ∧ G.g2 * G.g1 = -(G.g1 * G.g2) ∧ G.g3 * G.g1 = -(G.g1 * G.g3) ∧
    G.g3 * G.g2 = -(G.g2 * G.g3) := by
  simp only [g0, g1, g2, g3]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cga_sort

theorem gamma_anticomm_E : G.E * G.g0 = -(G.g0 * G.E) ∧ G.E * G.g1 = -(G.g1 * G.E) ∧
    G.E * G.g2 = -(G.g2 * G.E) ∧ G.E * G.g3 = -(G.g3 * G.E) := by
  simp only [g0, g1, g2, g3, E]; refine ⟨?_, ?_, ?_, ?_⟩ <;> cga_sort

/-- `γ⁰γ¹γ²γ³ = k`, and `i γ⁰γ¹γ²γ³ = −j`: the chirality is the tessarine `j`, with `Clifford.gamma5`'s sign. -/
theorem gamma0123 : G.g0 * (G.g1 * (G.g2 * G.g3)) = G.I3 := by simp only [g0, g1, g2, g3, I3]; cga_sort
theorem gamma5 : G.I5 * (G.g0 * (G.g1 * (G.g2 * G.g3))) = -G.E := by
  simp only [g0, g1, g2, g3, I5, E]; cga_sort

/-- The null pair is the time direction split by chirality. -/
theorem n_eq_gamma : G.n = G.g0 * (1 + G.E) := by simp only [n, g0, E]; cga_sort; abel
theorem nb_eq_gamma : G.nb = -(G.g0 * (1 - G.E)) := by simp only [nb, g0, E]; cga_sort; abel

end CGA

/-! ## The model: the Clifford algebra itself -/

section Model

open CliffordAlgebra

/-- The weights `(1, 1, 1, 1, −1)`: `e₁ e₂ e₃ e₊ e₋`. -/
def w : Fin 5 → ℚ := ![1, 1, 1, 1, -1]

/-- The form of signature `(4, 1)`. -/
abbrev Q : QuadraticForm ℚ (Fin 5 → ℚ) := QuadraticMap.weightedSumSquares ℚ w

/-- The basis vector `a`. -/
def gen (a : Fin 5) : CliffordAlgebra Q := ι Q (Pi.single a 1)

theorem gen_sq (a : Fin 5) : gen a * gen a = algebraMap ℚ _ (w a) := by
  rw [gen, ι_sq_scalar]
  congr 1
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem gen_anti {a b : Fin 5} (h : a ≠ b) : gen b * gen a = -(gen a * gen b) := by
  have hp : QuadraticMap.polar Q (Pi.single a 1) (Pi.single b 1) = 0 := by
    simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five]
    fin_cases a <;> fin_cases b <;> simp_all [w]
  have := ι_mul_ι_add_swap (Q := Q) (Pi.single a 1) (Pi.single b 1)
  rw [hp, map_zero] at this
  exact eq_neg_of_add_eq_zero_right this

/-- **The relations hold in Cl(4,1)**. -/
def model : CGA (CliffordAlgebra Q) where
  e1 := gen 0
  e2 := gen 1
  e3 := gen 2
  ep := gen 3
  em := gen 4
  e1_sq := by rw [gen_sq]; simp [w]
  e2_sq := by rw [gen_sq]; simp [w]
  e3_sq := by rw [gen_sq]; simp [w]
  ep_sq := by rw [gen_sq]; simp [w]
  em_sq := by rw [gen_sq]; simp [w]
  e21 := gen_anti (by decide)
  e31 := gen_anti (by decide)
  e32 := gen_anti (by decide)
  ep1 := gen_anti (by decide)
  ep2 := gen_anti (by decide)
  ep3 := gen_anti (by decide)
  em1 := gen_anti (by decide)
  em2 := gen_anti (by decide)
  em3 := gen_anti (by decide)
  emp := gen_anti (by decide)

/-- The model is not the zero ring, so nothing above is vacuous. -/
theorem model_nontrivial : Nontrivial (CliffordAlgebra Q) :=
  haveI : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  inferInstance

end Model

end AlgebraicPhysics.Conformal
