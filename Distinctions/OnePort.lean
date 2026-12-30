import Distinctions.Probes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Which loops can share a port

All probes agree on odds only if every loop at a node keeps the same opposite (`Probes.lean`). Here is which loops can be at one port together. A loop is one `+` and one `×`,
`x + y = s` and `x × y = p`, and once round it is `x ↦ s − p / x`.

**Ports that hold real numbers.**

* Any two steps that keep the same opposite and do not mirror can be done in either order (`turns_commute`): they are turns about one axis.
* Two different loops never share a port, with one exception: `s, p` and `0, −p` (`real_share`, `real_exception`).

**Ports that hold complex numbers.**

* The opposite cannot be a table any more: every table has a value that is its own opposite (`table_fails`). With a `conj` in it, it can, and then it is `p/q ↦ −(z p̄ + R q̄) / (p̄ + z̄ q̄)`
  for some `z` with `|z|² < R` (`shape`).
* A loop keeps it exactly when `|p| = R` and `s = −(z + p z̄ / R)` (`keeps_iff`). For a given loop these `z` are a chord of the disc of radius `√R`. So **loops share a port when they have the same
  `|p|` and their chords meet**.
* **While `s` and `p` are real, nothing is gained**: the same two loops at most (`still_strict`).
* With other numbers there is one loop for every `p` of the right size (`room`).

**From `0` and `1` alone.** The loop of `0` and `1` gives `i`, and a tree over it gives `2 / (2 − i)` and `(2 + i) / (2 − i)`. The loop with those shares a port with the loop of `1` and `1`
(`share_example`). Their order matters (`order_matters`), and the first never comes back, however often it is repeated (`never_back`).

So real ports leave no room for turns about two axes, and ports with `i` do, with nothing put in but `0` and `1`. That is about opposites only. `OneGraph.lean` puts both loops in one graph and
finds that no value at the port fits both, so such a graph never holds together.
-/

namespace Distinctions.OnePort

open Matrix Distinctions.Probes ComplexConjugate

/-! ## Real numbers -/

/-- What a kept opposite says about a step, entry by entry. -/
theorem kept {g : Step} {J : Table} (hJ : J * J = -1) (h : g • Opp.of J hJ = Opp.of J hJ) (d : 0 < g.1.det) : g.1 * J = J * g.1 := by
  refine ((keeps_iff g hJ).1 h).resolve_right fun c => ?_
  obtain ⟨a, t⟩ := opp_entries hJ
  have k11 : J 1 1 = -J 0 0 := by linear_combination t
  have m0 : J 1 0 ≠ 0 := fun m0 => by rw [m0] at a; nlinarith [sq_nonneg (J 0 0)]
  have e0 := congrFun (congrFun c 0) 0
  have e1 := congrFun (congrFun c 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, k11] at e0 e1
  have tr : g.1 1 1 = -g.1 0 0 := by
    linear_combination (mul_eq_zero.1 (show J 1 0 * (g.1 0 0 + g.1 1 1) = 0 by linear_combination e1)).resolve_left m0
  rw [Matrix.det_fin_two, tr] at d
  have z : (g.1 0 1 * J 1 0 - J 0 1 * g.1 1 0) ^ 2 = 4 * g.1 0 0 ^ 2 * J 0 0 ^ 2 + 4 * (g.1 0 1 * g.1 1 0) * (1 + J 0 0 ^ 2) := by
    linear_combination (g.1 0 1 * J 1 0 + J 0 1 * g.1 1 0 - 2 * g.1 0 0 * J 0 0) * e0 - 4 * g.1 0 1 * g.1 1 0 * a
  nlinarith [sq_nonneg (g.1 0 1 * J 1 0 - J 0 1 * g.1 1 0), sq_nonneg (g.1 0 0), mul_pos d (show 0 < 1 + J 0 0 ^ 2 by positivity)]

/-- **With real numbers, turns that keep the same opposite can be made in either order.** -/
theorem turns_commute {g h : Step} {o : Opp} (hg : g • o = o) (hh : h • o = o) (dg : 0 < g.1.det) (dh : 0 < h.1.det) : g * h = h * g := by
  obtain ⟨s, J, hJ, rfl⟩ := o
  obtain ⟨a, t⟩ := opp_entries hJ
  have k11 : J 1 1 = -J 0 0 := by linear_combination t
  have m0 : J 1 0 ≠ 0 := fun m0 => by rw [m0] at a; nlinarith [sq_nonneg (J 0 0)]
  have eg := kept hJ hg dg
  have eh := kept hJ hh dh
  have g0 := congrFun (congrFun eg 0) 0
  have g1 := congrFun (congrFun eg 1) 0
  have h0 := congrFun (congrFun eh 0) 0
  have h1 := congrFun (congrFun eh 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, k11] at g0 g1 h0 h1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> apply mul_left_cancel₀ m0
  · linear_combination h.1 1 0 * g0 - g.1 1 0 * h0
  · apply mul_left_cancel₀ m0
    linear_combination J 1 0 * ((h.1 1 1 - h.1 0 0) * g0 - (g.1 1 1 - g.1 0 0) * h0) + J 0 1 * (g.1 1 0 * h1 - h.1 1 0 * g1)
  · linear_combination h.1 1 0 * g1 - g.1 1 0 * h1
  · linear_combination g.1 1 0 * h0 - h.1 1 0 * g0

/-- What `s` and `p` have to be. -/
theorem round_kept {s p : ℝ} {hp : p ≠ 0} {J : Table} (hJ : J * J = -1) (h : round s p hp • Opp.of J hJ = Opp.of J hJ) :
    J 1 0 ≠ 0 ∧ (J 1 0 * s = 2 * J 0 0 ∧ J 1 0 * p = -J 0 1 ∨ s = 0 ∧ J 1 0 * p = J 0 1) := by
  obtain ⟨a, t⟩ := opp_entries hJ
  have k11 : J 1 1 = -J 0 0 := by linear_combination t
  have m0 : J 1 0 ≠ 0 := fun m0 => by rw [m0] at a; nlinarith [sq_nonneg (J 0 0)]
  refine ⟨m0, ?_⟩
  rcases (Probes.keeps_iff _ hJ).1 h with c | c
  all_goals
    have e0 := congrFun (congrFun c 1) 0
    have e1 := congrFun (congrFun c 1) 1
    simp [round_table, Matrix.mul_apply, Fin.sum_univ_two, k11] at e0 e1
  · left; constructor <;> linarith
  · right; exact ⟨by tauto, by linarith⟩

/-- **With real numbers, two loops at one port are the same loop**, except for the pair `s, p` and `0, −p`. -/
theorem real_share {s p s' p' : ℝ} {hp : p ≠ 0} {hp' : p' ≠ 0} {o : Opp} (h : round s p hp • o = o) (h' : round s' p' hp' • o = o) :
    (s = s' ∧ p = p') ∨ (p' = -p ∧ (s = 0 ∨ s' = 0)) := by
  obtain ⟨_, J, hJ, rfl⟩ := o
  obtain ⟨m0, k⟩ := round_kept hJ h
  obtain ⟨-, k'⟩ := round_kept hJ h'
  rcases k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases k' with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact .inl ⟨mul_left_cancel₀ m0 (a.trans a'.symm), mul_left_cancel₀ m0 (b.trans b'.symm)⟩
  · exact .inr ⟨mul_left_cancel₀ m0 (by linear_combination b' + b), .inr a'⟩
  · exact .inr ⟨mul_left_cancel₀ m0 (by linear_combination b' + b), .inl a⟩
  · exact .inl ⟨a.trans a'.symm, mul_left_cancel₀ m0 (b.trans b'.symm)⟩

/-- That pair does share one. -/
theorem real_exception {s p : ℝ} (h : s ^ 2 < 4 * p) (hp : p ≠ 0) : ∃ o : Opp, round s p hp • o = o ∧ round 0 (-p) (neg_ne_zero.2 hp) • o = o := by
  obtain ⟨o, k, -⟩ := sum_product_chooses h hp
  refine ⟨o, k, ?_⟩
  obtain ⟨_, J, hJ, rfl⟩ := o
  have d : 0 < (round s p hp).1.det := by rw [round_table, Matrix.det_fin_two]; simp; nlinarith [sq_nonneg s]
  have c := kept hJ k d
  obtain ⟨a, t⟩ := opp_entries hJ
  have e1 := congrFun (congrFun c 1) 1
  simp [round_table, Matrix.mul_apply, Fin.sum_univ_two] at e1
  have k11 : J 1 1 = -J 0 0 := by linear_combination t
  refine (Probes.keeps_iff _ hJ).2 (.inr ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [round_table, Matrix.mul_apply, Fin.sum_univ_two, k11, e1] <;> ring

/-! ## Complex numbers -/

abbrev CTable := Matrix (Fin 2) (Fin 2) ℂ
abbrev CVal := Fin 2 → ℂ

/-- Both pairs are the same value when this is `0`. -/
def cross (u v : CVal) : ℂ := u 0 * v 1 - u 1 * v 0

/-- **A table is no opposite here**: some value is its own. -/
theorem table_fails (J : CTable) : ∃ v : CVal, v ≠ 0 ∧ cross v (J *ᵥ v) = 0 := by
  by_cases c : J 1 0 = 0
  · exact ⟨![1, 0], fun e => by simpa using congrFun e 0, by simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c]⟩
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (J 1 0) (J 1 1 - J 0 0) (-J 0 1))
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero c ⟨d, hd⟩
    exact ⟨![x, 1], fun e => by simpa using congrFun e 1, by simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hx⟩

/-- The value with `conj` taken of both parts. -/
def bar (v : CVal) : CVal := fun i => conj (v i)

/-- An opposite: done twice it returns every value, and no value is its own. -/
structure Opposite (J : CTable) : Prop where
  twice : ∃ k : ℂ, J * J.map conj = k • 1
  other : ∀ v, v ≠ 0 → cross v (J *ᵥ bar v) ≠ 0

/-- The opposite with the numbers `z` and `R`. -/
def opp (z : ℂ) (R : ℝ) : CTable := !![-z, -R; 1, conj z]

/-- How far a value is from its opposite. -/
theorem apart (z : ℂ) (R : ℝ) (v : CVal) : (cross v (opp z R *ᵥ bar v)) = ((Complex.normSq (v 0 + z * v 1) + (R - Complex.normSq z) * Complex.normSq (v 1) : ℝ) : ℂ) := by
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_add, map_mul]
  simp [cross, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem opp_opposite {z : ℂ} {R : ℝ} (h : Complex.normSq z < R) : Opposite (opp z R) := by
  refine ⟨⟨Complex.normSq z - R, ?_⟩, fun v hv => ?_⟩
  · rw [Complex.normSq_eq_conj_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [opp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [apart, Complex.ofReal_ne_zero]
    intro e
    have a := Complex.normSq_nonneg (v 0 + z * v 1)
    have b := mul_nonneg (sub_pos.2 h).le (Complex.normSq_nonneg (v 1))
    have b0 : v 1 = 0 := Complex.normSq_eq_zero.1 ((mul_eq_zero.1 (by linarith : (R - Complex.normSq z) * Complex.normSq (v 1) = 0)).resolve_left (sub_pos.2 h).ne')
    have a0 : v 0 = 0 := by simpa [b0] using Complex.normSq_eq_zero.1 (by linarith : Complex.normSq (v 0 + z * v 1) = 0)
    exact hv (by ext i; fin_cases i <;> simp [a0, b0])

/-- **Every opposite is one of these**, up to size. -/
theorem shape {J : CTable} (h : Opposite J) : ∃ z R, Complex.normSq z < R ∧ ∃ l : ℂ, l ≠ 0 ∧ J = l • opp z R := by
  obtain ⟨⟨k, hk⟩, ho⟩ := h
  have c0 : J 1 0 ≠ 0 := fun c0 => ho ![1, 0] (fun e => by simpa using congrFun e 0) (by simp [cross, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c0])
  have e00 := congrFun (congrFun hk 0) 0
  have e10 := congrFun (congrFun hk 1) 0
  have e11 := congrFun (congrFun hk 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10 e11
  have cc : conj (J 1 0) ≠ 0 := (map_ne_zero _).2 c0
  have d : J 1 1 / J 1 0 = conj (-(J 0 0 / J 1 0)) := by
    rw [map_neg, map_div₀, div_eq_iff c0]; field_simp; linear_combination e10
  have r : conj (J 0 1 / J 1 0) = J 0 1 / J 1 0 := by
    have dd : J 1 1 * conj (J 1 0) = -(J 1 0 * conj (J 0 0)) := by linear_combination e10
    have dc : conj (J 1 1) * J 1 0 = -(conj (J 1 0) * J 0 0) := by simpa using congrArg conj dd
    rw [map_div₀, div_eq_div_iff cc c0]
    apply mul_left_cancel₀ (mul_ne_zero c0 cc)
    linear_combination (J 1 0 * conj (J 1 0)) * (e11 - e00) - conj (J 1 1) * J 1 0 * dd + J 1 0 * conj (J 0 0) * dc
  obtain ⟨R, hR⟩ := Complex.conj_eq_iff_real.1 r
  have e : J = J 1 0 • opp (-(J 0 0 / J 1 0)) (-R) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [opp, ← d] <;> simp [← hR] <;> field_simp
  refine ⟨_, _, ?_, _, c0, e⟩
  set z := -(J 0 0 / J 1 0)
  by_contra hc
  push Not at hc
  have a0 : 0 ≤ Complex.normSq z - -R := by linarith
  refine ho ![-z + (√(Complex.normSq z - -R) : ℝ), 1] (fun e => by simpa using congrFun e 1) ?_
  have f : ∀ v, cross v (J *ᵥ bar v) = J 1 0 * cross v (opp z (-R) *ᵥ bar v) := fun v => by
    conv_lhs => rw [e]
    rw [Matrix.smul_mulVec]; simp [cross]; ring
  rw [f, apart]
  have : Complex.normSq ((√(Complex.normSq z - -R) : ℝ) : ℂ) = Complex.normSq z - -R := by rw [Complex.normSq_ofReal, Real.mul_self_sqrt a0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, map_one]
  rw [show -z + ((√(Complex.normSq z - -R) : ℝ) : ℂ) + z = ((√(Complex.normSq z - -R) : ℝ) : ℂ) by ring, this]
  simp
  right; ring

/-- Once round the loop. -/
def turn (s p : ℂ) : CTable := !![s, -p; 1, 0]

/-- A step keeps an opposite when it takes opposites to opposites. -/
def Keeps (S J : CTable) : Prop := ∀ v, cross (S *ᵥ (J *ᵥ bar v)) (J *ᵥ bar (S *ᵥ v)) = 0

/-- **Which opposites a loop keeps**: `|p| = R`, and `z` on one chord of the disc. -/
theorem keeps_iff {s p z : ℂ} {R : ℝ} (hp : p ≠ 0) (h : Complex.normSq z < R) : Keeps (turn s p) (opp z R) ↔ ‖p‖ = R ∧ R * s = -(R * z + p * conj z) := by
  have R0 : 0 < R := (Complex.normSq_nonneg z).trans_lt h
  have Rc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 R0.ne'
  have pc : conj p ≠ 0 := (map_ne_zero _).2 hp
  have N : ‖p‖ = R ↔ conj p * p = (R : ℂ) ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_inj]
    exact ⟨fun e => by rw [e], fun e => (sq_eq_sq₀ (norm_nonneg p) R0.le).1 e⟩
  rw [N]
  constructor
  · intro H
    have a := H ![0, 1]
    have b := H ![1, 0]
    have c := H ![1, 1]
    simp [cross, turn, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b c
    have q : R * s = -(R * z + p * conj z) := by
      apply mul_left_cancel₀ pc; linear_combination a
    have q' : R * conj s = -(R * conj z + conj p * z) := by simpa using congrArg conj q
    refine ⟨?_, q⟩
    have w : ((R - Complex.normSq z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 h).ne'
    push_cast at w
    rw [Complex.normSq_eq_conj_mul_self] at w
    by_cases z0 : z = 0
    · have s0 : s = 0 := by simpa [z0, Rc] using q
      simp [z0, s0] at c
      linear_combination c
    · apply mul_left_cancel₀ (mul_ne_zero z0 w)
      linear_combination (R : ℂ) ^ 2 * b + (z * (R * conj s + R * conj z)) * q + (z * (R * z) - z * (R * z + p * conj z) + R * p) * q'
  · rintro ⟨n, q⟩ v
    have q' : R * conj s = -(R * conj z + conj p * z) := by simpa using congrArg conj q
    have E0 : (R : ℂ) ^ 2 * (opp z R *ᵥ bar (turn s p *ᵥ v)) 0 = R * conj p * (turn s p *ᵥ (opp z R *ᵥ bar v)) 0 := by
      simp [turn, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination conj (v 0) * (-(R * z) * q' + conj p * z * q + (R - z * conj z) * n) + conj (v 1) * (R * conj p * q)
    have E1 : (R : ℂ) * (opp z R *ᵥ bar (turn s p *ᵥ v)) 1 = conj p * (turn s p *ᵥ (opp z R *ᵥ bar v)) 1 := by
      simp [turn, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination conj (v 0) * q'
    apply mul_left_cancel₀ (pow_ne_zero 2 Rc)
    rw [cross, mul_zero]
    linear_combination R * (turn s p *ᵥ (opp z R *ᵥ bar v)) 0 * E1 - (turn s p *ᵥ (opp z R *ᵥ bar v)) 1 * E0

/-- **There is a loop for every `p` of the right size.** -/
theorem room {z p : ℂ} (hz : Complex.normSq z < 1) (hp : ‖p‖ = 1) : Keeps (turn (-(z + p * conj z)) p) (opp z 1) :=
  (keeps_iff (fun e => by simp [e] at hp) hz).2 ⟨hp, by push_cast; ring⟩

/-- **While `s` and `p` are real, a port with `i` is as strict as one without.** -/
theorem still_strict {s p s' p' : ℝ} (hp : p ≠ 0) (hp' : p' ≠ 0) {z : ℂ} {R : ℝ} (h : Complex.normSq z < R) (k : Keeps (turn s p) (opp z R)) (k' : Keeps (turn s' p') (opp z R)) :
    (s = s' ∧ p = p') ∨ (p' = -p ∧ (s = 0 ∨ s' = 0)) := by
  have R0 : 0 < R := (Complex.normSq_nonneg z).trans_lt h
  have key : ∀ {s p : ℝ}, p ≠ 0 → Keeps (turn s p) (opp z R) → (p = R ∧ s = -(2 * z.re)) ∨ (p = -R ∧ s = 0) := fun {s p} hp k => by
    obtain ⟨n, q⟩ := (keeps_iff (Complex.ofReal_ne_zero.2 hp) h).1 k
    have re := congrArg Complex.re q
    simp at re
    rw [Complex.norm_real, Real.norm_eq_abs] at n
    rcases abs_choice p with e | e <;> rw [e] at n
    · left; refine ⟨n, mul_left_cancel₀ R0.ne' ?_⟩; rw [n] at re; linear_combination re
    · right; have n' : p = -R := by linarith
      refine ⟨n', (mul_eq_zero.1 (?_ : R * s = 0)).resolve_left R0.ne'⟩; rw [n'] at re; linear_combination re
  rcases key hp k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases key hp' k' with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact .inl ⟨by rw [b, b'], by rw [a, a']⟩
  · exact .inr ⟨by rw [a', a], .inr b'⟩
  · exact .inr ⟨by rw [a', a, neg_neg], .inl b⟩
  · exact .inl ⟨by rw [b, b'], by rw [a, a']⟩

/-! ## From `0` and `1` alone -/

open Complex (I)

/-- `i` is what fits the loop of `0` and `1`, and the rest is a tree over it. -/
noncomputable def s₁ : ℂ := 2 / (2 - I)
noncomputable def p₁ : ℂ := (2 + I) / (2 - I)

theorem two_sub : (2 - I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.im e

theorem s₁_eq : s₁ = (4 + 2 * I) / 5 := by rw [s₁, div_eq_div_iff two_sub (by norm_num)]; linear_combination 2 * Complex.I_sq
theorem p₁_eq : p₁ = (3 + 4 * I) / 5 := by rw [p₁, div_eq_div_iff two_sub (by norm_num)]; linear_combination 4 * Complex.I_sq

/-- **The loop of `1` and `1` shares a port with this one.** -/
theorem share_example : Keeps (turn 1 1) (opp (-1 / 2) 1) ∧ Keeps (turn s₁ p₁) (opp (-1 / 2) 1) := by
  have z : Complex.normSq (-1 / 2) < 1 := by simp [Complex.normSq_apply]; norm_num
  have c : conj (-1 / 2 : ℂ) = -1 / 2 := by simp [map_ofNat]
  have n : ‖p₁‖ = 1 := by
    have e : (2 + I : ℂ) = conj (2 - I) := by simp [map_ofNat]
    rw [p₁, e, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 two_sub)]
  refine ⟨?_, ?_⟩
  · convert room (p := 1) z (by simp) using 2; rw [c]; norm_num
  · convert room z n using 2; rw [c, s₁_eq, p₁_eq]; ring

/-- **Their order matters.** -/
theorem order_matters : ∀ l : ℂ, turn 1 1 * turn s₁ p₁ ≠ l • (turn s₁ p₁ * turn 1 1) := by
  intro l e
  have a := congrFun (congrFun e 1) 0
  have b := congrFun (congrFun e 1) 1
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two] at a b
  have q : s₁ = p₁ := by rw [a, b]
  rw [s₁_eq, p₁_eq] at q
  have := congrArg Complex.im q
  norm_num at this

/-- What fits it: `i`, and `(4 − 3 i) / 5`. -/
theorem fits_example : turn s₁ p₁ *ᵥ ![I, 1] = I • ![I, 1] ∧ turn s₁ p₁ *ᵥ ![(4 - 3 * I) / 5, 1] = ((4 - 3 * I) / 5) • ![(4 - 3 * I) / 5, 1] := by
  have q := Complex.I_sq
  constructor <;> ext i <;> fin_cases i <;> simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s₁_eq, p₁_eq]
  · linear_combination (2 / 5) * q
  · linear_combination (-3 / 5) * q

theorem pow_fits {S : CTable} {v : CVal} {a : ℂ} (h : S *ᵥ v = a • v) (n : ℕ) : S ^ n *ᵥ v = a ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- **It never comes back**: no number of rounds leaves every value alone. -/
theorem never_back {n : ℕ} (hn : 0 < n) (l : ℂ) : turn s₁ p₁ ^ n ≠ l • 1 := by
  intro e
  have a := congrFun (pow_fits fits_example.1 n) 1
  have b := congrFun (pow_fits fits_example.2 n) 1
  rw [e] at a b
  simp [Matrix.smul_mulVec] at a b
  set u : ℂ := (4 - 3 * I) / 5 * (-I) with hu
  have u1 : u ^ n = 1 := by
    rw [hu, mul_pow, ← b, a, ← mul_pow]; simp
  have uv : u * conj u = 1 := by rw [hu]; simp [map_ofNat]; linear_combination ((9 * I ^ 2 - 25) / 25) * Complex.I_sq
  have v1 : conj u ^ n = 1 := by rw [← map_pow, u1, map_one]
  have int : IsIntegral ℤ (u + conj u) := (IsIntegral.of_pow hn (by rw [u1]; exact isIntegral_one)).add (IsIntegral.of_pow hn (by rw [v1]; exact isIntegral_one))
  have val : u + conj u = algebraMap ℚ ℂ (-6 / 5) := by rw [hu]; simp [map_ofNat]; linear_combination (6 / 5) * Complex.I_sq
  rw [val, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
  have : (5 * m : ℤ) = -6 := by
    have : (5 * m : ℚ) = -6 := by rw [show (m : ℚ) = -6 / 5 from by simpa using hm]; norm_num
    exact_mod_cast this
  omega

end Distinctions.OnePort
