import Distinctions.Never

/-!
# The same relation has the same odds

`SquaredRule.lean` assumes two things that sound alike: turning or mirroring both ends of a port changes no frequency (`Odds.alike`), and an outcome that comes to
"the near value is `u`" leaves the far end as `u` does (the last part of `Asks`). Here both follow from one statement about the relation that is left.

**A relation to the far end** is a table `T`, with a row for each thing the far end is related to. It reads `T v` at the far value `v`. `D T v` is how often the far
end gives `v` when `T` is the relation. Assumed (`Relational`): `D T v` is not negative, exactly one of `v` and its opposite occurs, and

* `same`: if two tables read alike, `T' (S v) = W (T v)` for all `v`, where `S` and `W` are renamings, then their odds are the same. A renaming keeps perpendicular
  things perpendicular and sizes in proportion: it turns, mirrors, or adds something that the far end is not related to.

A shared port is the table `equal`, and once the near end has given `u` the table is one row, `row u`. So the frequency of `u` and `v` together is `both D u v`.
After an outcome `O i` of a question about the near port and three more, the table is `left`: the outcome, the certain relation and the port, joined. An outcome that says `u` leaves
`row u` and a factor that the far end is not related to (`left_factor`), so it is the same relation.

`relational_odds` and `relational_asks` give the two old assumptions, and `squared_rule_of_same` the squared rule. The question no longer has to say what its outcomes mean:
`Tells` is assumed for any three outcomes. The squared rule meets it all (`born_relational`, `born_tells`).

**What this brings to light**: tables are joined by multiplying and adding (`left`). That was already in `Question.seen`. It is assumed, not explained.
-/

namespace Distinctions.Same

open Matrix Kronecker Distinctions.Ports Distinctions.Reading Distinctions.SquaredRule

/-- How often the far end gives a value, for each relation it can have to other things. -/
abbrev FarOdds := ∀ (κ : Type) [Fintype κ], Matrix κ (Fin 2) ℚ → Val → ℝ

/-- **Odds that belong to the relation.** -/
structure Relational (D : FarOdds) : Prop where
  nonneg : ∀ (κ : Type) [Fintype κ] (T : Matrix κ (Fin 2) ℚ) (v : Val), T ≠ 0 → v ≠ 0 → 0 ≤ D κ T v
  /-- Exactly one of the two answers occurs. -/
  one : ∀ (κ : Type) [Fintype κ] (T : Matrix κ (Fin 2) ℚ) (v : Val), T ≠ 0 → v ≠ 0 → D κ T v + D κ T (opp v) = 1
  /-- **The same relation has the same odds**, whatever its parts are called. -/
  same : ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] (T : Matrix κ (Fin 2) ℚ) (T' : Matrix κ' (Fin 2) ℚ) (W : Matrix κ' κ ℚ)
    (S : Matrix (Fin 2) (Fin 2) ℚ) (y z : ℚ) (v : Val), y ≠ 0 → z ≠ 0 → Wᵀ * W = y • 1 → Sᵀ * S = z • 1 → T ≠ 0 → v ≠ 0 →
    T' * S = W * T → D κ' T' (S *ᵥ v) = D κ T v

/-- What is left of a shared port once the near end has given `u`: it reads `p s − q r`. -/
def row (u : Val) : Matrix (Fin 1) (Fin 2) ℚ := !![-u 1, u 0]

theorem row_reads (u v : Val) : (row u *ᵥ v) 0 = reads u v := by
  simp [row, reads_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- How often `u` and `v` occur together: the near end gives `u`, and then the far end gives `v`. -/
def both (D : FarOdds) (u v : Val) : ℝ := D (Fin 2) (equal ℚ)ᵀ u * D (Fin 1) (row u) v

/-- Three outcomes about the near port and three more, where a relation `P` on the three is certain. Nothing is said about what they mean. -/
structure Three where
  P : Matrix (Fin 8) (Fin 8) ℚ
  P_sq : P * P = P
  P_symm : Pᵀ = P
  P_ne : P ≠ 0
  O : Fin 3 → Steps
  O_sq : ∀ i, O i * O i = O i
  O_symm : ∀ i, (O i)ᵀ = O i
  total : ∑ i, O i = 1

/-- The outcome joined to the certain relation. -/
def Three.joined (Q : Three) (i : Fin 3) : Steps := Q.O i * (1 ⊗ₖ Q.P)

/-- **What an outcome leaves the far end related to**: the outcome, the certain relation and the port, joined at the near port. -/
def Three.left (Q : Three) (i : Fin 3) : Matrix ((Fin 2 × Fin 8) × Fin 8) (Fin 2) ℚ :=
  fun k f => ∑ n, (Q.joined i) k.1 (n, k.2) * equal ℚ n f

/-- **Three outcomes occur with some frequencies, and send no message**: the far end gives what it gives when nothing is asked. -/
def Tells (D : FarOdds) : Prop := ∀ Q : Three, ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧
  ∀ v, v ≠ 0 → ∑ i, t i * D _ (Q.left i) v = D (Fin 2) (equal ℚ) v

/-- A question whose outcomes say something is one. -/
def ofQuestion (Q : Question) : Three := ⟨Q.P, Q.P_sq, Q.P_symm, Q.P_ne, Q.O, Q.O_sq, Q.O_symm, Q.total⟩

/-- The lengths of the columns before the port is joined. -/
theorem Three.gram (Q : Three) (i : Fin 3) :
    (Q.joined i)ᵀ * (Q.joined i) = (1 ⊗ₖ Q.P) * Q.O i * (1 ⊗ₖ Q.P) := by
  rw [Three.joined, Matrix.transpose_mul, Q.O_symm, both_symm, Q.P_symm, Matrix.transpose_one, mul_assoc, ← mul_assoc (Q.O i) (Q.O i), Q.O_sq, mul_assoc]

theorem diag_nonneg (Q : Three) (k : Fin 8) : 0 ≤ Q.P k k := by
  have : (Q.Pᵀ * Q.P) k k = Q.P k k := by rw [Q.P_symm, Q.P_sq]
  rw [← this, Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_self_nonneg _

theorem diag_pos (Q : Three) : ∃ k, 0 < Q.P k k := by
  by_contra h
  push Not at h
  apply Q.P_ne
  ext i k
  have e : (Q.Pᵀ * Q.P) k k = Q.P k k := by rw [Q.P_symm, Q.P_sq]
  rw [Matrix.mul_apply] at e
  have z : ∑ l, Q.Pᵀ k l * Q.P l k = 0 := by rw [e]; exact le_antisymm (h k) (diag_nonneg Q k)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (Q.P l k))).1 z i (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

/-- **An outcome that says `u` leaves `row u`**, and a factor `W` that the far end is not related to. -/
theorem left_factor (Q : Question) (i : Fin 3) : ∃ (W : Matrix ((Fin 2 × Fin 8) × Fin 8) (Fin 1) ℚ) (y : ℚ), y ≠ 0 ∧ Wᵀ * W = y • 1 ∧
    (ofQuestion Q).left i = W * row (Q.u i) := by
  set B := (ofQuestion Q).joined i with hB
  have g : Bᵀ * B = Q.w i • (keep (Q.u i) ⊗ₖ Q.P) := by rw [← Q.seen i]; exact (ofQuestion Q).gram i
  have ent : ∀ n n' k, ∑ m, B m (n, k) * B m (n', k) = Q.w i * (keep (Q.u i) n n' * Q.P k k) := fun n n' k => by
    have := congrFun (congrFun g (n, k)) (n', k)
    rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply] at this
    simpa using this
  set a := Q.u i 0 with ha
  set b := Q.u i 1 with hb
  have s := (size_pos (Q.u_ne i)).ne'
  have s' : a ^ 2 + b ^ 2 ≠ 0 := s
  -- the opposite of `u` is ruled out
  have none : ∀ m k, a * B m (1, k) - b * B m (0, k) = 0 := fun m k => by
    have z : ∑ m, (a * B m (1, k) - b * B m (0, k)) * (a * B m (1, k) - b * B m (0, k)) = 0 := by
      have e : ∀ m, (a * B m (1, k) - b * B m (0, k)) * (a * B m (1, k) - b * B m (0, k)) =
          a ^ 2 * (B m (1, k) * B m (1, k)) - 2 * a * b * (B m (0, k) * B m (1, k)) + b ^ 2 * (B m (0, k) * B m (0, k)) := fun m => by ring
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ent, ent, ent]
      simp [keep, ← ha, ← hb]; ring
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun m _ => mul_self_nonneg _)).1 z m (Finset.mem_univ _))
  let W : Matrix ((Fin 2 × Fin 8) × Fin 8) (Fin 1) ℚ := fun k _ => (a * B k.1 (0, k.2) + b * B k.1 (1, k.2)) / (a ^ 2 + b ^ 2)
  have part : ∀ m k, B m (0, k) = W (m, k) 0 * a ∧ B m (1, k) = W (m, k) 0 * b := fun m k => by
    have := none m k
    simp only [W]
    constructor <;> field_simp
    · linear_combination -b * this
    · linear_combination a * this
  refine ⟨W, ∑ k, W k 0 * W k 0, ?_, ?_, ?_⟩
  · intro z
    have zero : ∀ k, W k 0 = 0 := fun k =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg _)).1 z k (Finset.mem_univ _))
    obtain ⟨k, hk⟩ := diag_pos (ofQuestion Q)
    have e0 := ent 0 0 k
    have e1 := ent 1 1 k
    simp only [(part _ k).1, zero, zero_mul, Finset.sum_const_zero] at e0
    simp only [(part _ k).2, zero, zero_mul, Finset.sum_const_zero] at e1
    have : Q.w i * (size (Q.u i) * Q.P k k) = 0 := by
      simp [keep] at e0 e1
      have hk' : Q.P k k ≠ 0 := hk.ne'
      simp only [size]
      have x0 : Q.w i * (Q.u i 0 ^ 2 * Q.P k k) = 0 := by simpa [Q.w_ne i, hk'] using e0
      have x1 : Q.w i * (Q.u i 1 ^ 2 * Q.P k k) = 0 := by simpa [Q.w_ne i, hk'] using e1
      linear_combination x0 + x1
    exact mul_ne_zero (Q.w_ne i) (mul_ne_zero s hk.ne') this
  · ext x y; fin_cases x; fin_cases y; simp [Matrix.mul_apply]
  · ext ⟨m, k⟩ f
    have e : (ofQuestion Q).left i (m, k) f = ∑ n, B m (n, k) * equal ℚ n f := rfl
    rw [e, Fin.sum_univ_two, (part m k).1, (part m k).2]
    fin_cases f <;> simp [equal, row, Matrix.mul_apply, ← ha, ← hb]

/-! ## Both old assumptions follow -/

section
variable {D : FarOdds} (R : Relational D)

theorem row_ne {u : Val} (h : u ≠ 0) : row u ≠ 0 := fun e => h (by
  have a := congrFun (congrFun e 0) 0
  have b := congrFun (congrFun e 0) 1
  simp [row] at a b
  ext i; fin_cases i <;> simp [a, b])

theorem equal_ne : equal ℚ ≠ 0 ∧ (equal ℚ)ᵀ ≠ 0 :=
  ⟨fun e => by simpa [equal] using congrFun (congrFun e 0) 1, fun e => by simpa [equal] using congrFun (congrFun e 0) 1⟩

theorem turn_sq : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ * !![0, -1; 1, 0] = (1 : ℚ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem turn_opp (v : Val) : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v = opp v := by
  ext i; fin_cases i <;> simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

include R in
/-- Each end alone gives each answer half the time. -/
theorem even_ends (v : Val) (hv : v ≠ 0) : D (Fin 2) (equal ℚ) v = 1 / 2 ∧ D (Fin 2) (equal ℚ)ᵀ v = 1 / 2 := by
  have a := R.same (Fin 2) (Fin 2) (equal ℚ) (equal ℚ) !![0, -1; 1, 0] !![0, -1; 1, 0] 1 1 v one_ne_zero one_ne_zero turn_sq turn_sq equal_ne.1 hv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [equal, Matrix.mul_apply, Fin.sum_univ_two])
  have b := R.same (Fin 2) (Fin 2) (equal ℚ)ᵀ (equal ℚ)ᵀ !![0, -1; 1, 0] !![0, -1; 1, 0] 1 1 v one_ne_zero one_ne_zero turn_sq turn_sq equal_ne.2 hv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [equal, Matrix.mul_apply, Fin.sum_univ_two])
  rw [turn_opp] at a b
  have c := R.one _ _ v equal_ne.1 hv
  have d := R.one _ _ v equal_ne.2 hv
  constructor <;> linarith

theorem one_row (k : ℚ) : ((k • 1 : Matrix (Fin 1) (Fin 1) ℚ))ᵀ * (k • 1 : Matrix (Fin 1) (Fin 1) ℚ) = (k ^ 2) • 1 := by
  ext i j; fin_cases i; fin_cases j; simp [pow_two]

include R

/-- **Turning or mirroring both ends alike changes nothing**, and the size of a pair does not matter. -/
theorem relational_odds : Odds (both D) := by
  have smul_ne : ∀ (k : ℚ) (x : Val), k ≠ 0 → x ≠ 0 → k • x ≠ 0 := fun k x hk hx => smul_ne_zero hk hx
  have r_left : ∀ (k : ℚ) (u v : Val), k ≠ 0 → u ≠ 0 → v ≠ 0 → D (Fin 1) (row (k • u)) v = D (Fin 1) (row u) v := fun k u v hk hu hv => by
    have := R.same _ _ (row u) (row (k • u)) (k • 1) 1 (k ^ 2) 1 v (pow_ne_zero 2 hk) one_ne_zero (one_row k) (by simp) (row_ne hu) hv
      (by ext i j; fin_cases i; fin_cases j <;> simp [row])
    rwa [Matrix.one_mulVec] at this
  have r_right : ∀ (k : ℚ) (u v : Val), k ≠ 0 → u ≠ 0 → v ≠ 0 → D (Fin 1) (row u) (k • v) = D (Fin 1) (row u) v := fun k u v hk hu hv => by
    have := R.same _ _ (row u) (row u) (k • 1) (k • 1) (k ^ 2) (k ^ 2) v (pow_ne_zero 2 hk) (pow_ne_zero 2 hk) (one_row k)
      (by rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, one_mul, pow_two]) (row_ne hu) hv (by simp)
    rwa [Matrix.smul_mulVec, Matrix.one_mulVec] at this
  have h : ∀ u, u ≠ 0 → D (Fin 2) (equal ℚ)ᵀ u = 1 / 2 := fun u hu => (even_ends R u hu).2
  refine ⟨fun k u v hk hu hv => ?_, fun k u v hk hu hv => ?_, fun u v hu hv => ?_, fun u v hu hv => ?_, fun S z u v hz hS hu hv => ?_⟩
  · rw [both, both, h _ (smul_ne k u hk hu), h u hu, r_left k u v hk hu hv]
  · rw [both, both, r_right k u v hk hu hv]
  · exact mul_nonneg (R.nonneg _ _ _ equal_ne.2 hu) (R.nonneg _ _ _ (row_ne hu) hv)
  · have a := R.one _ (row u) v (row_ne hu) hv
    have b := R.one _ (row (opp u)) v (row_ne (opp_ne hu)) hv
    simp only [both, h u hu, h _ (opp_ne hu)]; linarith
  · have ne : S *ᵥ u ≠ 0 := fun e => by
      have : z • u = 0 := by rw [← Matrix.one_mulVec u, ← Matrix.smul_mulVec, ← hS, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
      exact (smul_ne z u hz hu) this
    have dt : S.det ≠ 0 := fun e => by
      have := congrArg Matrix.det hS
      rw [Matrix.det_mul, Matrix.det_transpose, e] at this
      simp at this
      exact hz (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
    have := R.same _ _ (row u) (row (S *ᵥ u)) (S.det • 1) S (S.det ^ 2) z v (pow_ne_zero 2 dt) hz (one_row _) hS (row_ne hu) hv
      (by ext i j; fin_cases i; fin_cases j <;>
            simp [row, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring)
    rw [both, both, h _ ne, h u hu, this]

/-- **An outcome that says `u` leaves the far end as `u` does.** -/
theorem counts (Q : Question) (i : Fin 3) (v : Val) (hv : v ≠ 0) : D _ ((ofQuestion Q).left i) v = D (Fin 1) (row (Q.u i)) v := by
  obtain ⟨W, y, hy, hW, e⟩ := left_factor Q i
  have := R.same _ _ (row (Q.u i)) ((ofQuestion Q).left i) W 1 y 1 v hy one_ne_zero hW (by simp) (row_ne (Q.u_ne i)) hv (by rw [Matrix.mul_one, e])
  rwa [Matrix.one_mulVec] at this

theorem relational_asks (H : Tells D) : Asks (both D) := by
  intro Q
  obtain ⟨t, t0, m⟩ := H (ofQuestion Q)
  refine ⟨fun i v => t i * D _ ((ofQuestion Q).left i) v, fun i v hv => ?_, fun x v hx hv => ?_, fun i => ⟨2 * t i, fun v hv => ?_⟩⟩
  · simp only [counts R Q i v hv]; exact mul_nonneg (t0 i) (R.nonneg _ _ _ (row_ne (Q.u_ne i)) hv)
  · rw [(half (relational_odds R) x v hx hv).2, m v hv, (even_ends R v hv).1]
  · simp only [both, (even_ends R _ (Q.u_ne i)).2, counts R Q i v hv]; ring

/-- **The squared rule, when the same relation has the same odds.** -/
theorem squared_rule_of_same (H : Tells D) (Z : ZeroNever (both D)) (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) :
    both D u v = (reads u v : ℝ) ^ 2 / (2 * size u * size v) := squared_rule (relational_odds R) Z (relational_asks R H) u v hu hv

/-- The same, with the reason for `ZeroNever`: the port rules something out, and settles what. -/
theorem squared_rule_of_same_port (H : Tells D) (h : Never.Settled (both D)) (s : Never.Something (both D)) (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) :
    both D u v = (reads u v : ℝ) ^ 2 / (2 * size u * size v) := squared_rule_of_same R H (Never.zero_never (relational_odds R) h s) u v hu hv
end

/-! ## The squared rule meets the assumptions -/

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The sum of the squares of what a table reads. -/
def total (T : Matrix κ (Fin 2) ℚ) (v : Val) : ℚ := ∑ k, (T *ᵥ v) k ^ 2

theorem total_nonneg (T : Matrix κ (Fin 2) ℚ) (v : Val) : 0 ≤ total T v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem total_smul (T : Matrix κ (Fin 2) ℚ) (k : ℚ) (v : Val) : total T (k • v) = k ^ 2 * total T v := by
  simp only [total, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem total_opp (T : Matrix κ (Fin 2) ℚ) (v : Val) : total T v + total T (opp v) = size v * ∑ k, (T k 0 ^ 2 + T k 1 ^ 2) := by
  simp only [total, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [opp, size, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem total_pos {T : Matrix κ (Fin 2) ℚ} {v : Val} (hT : T ≠ 0) (hv : v ≠ 0) : 0 < total T v + total T (opp v) := by
  rw [total_opp]
  refine mul_pos (size_pos hv) ?_
  by_contra h
  have z := le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun k _ => by positivity)
  apply hT
  ext k f
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 z k (Finset.mem_univ _)
  fin_cases f <;> simp <;> nlinarith [sq_nonneg (T k 0), sq_nonneg (T k 1)]

/-- A renaming multiplies the sum of the squares by its size. -/
theorem total_rename [DecidableEq κ] {W : Matrix κ' κ ℚ} {y : ℚ} (h : Wᵀ * W = y • 1) (x : κ → ℚ) : ∑ k, (W *ᵥ x) k ^ 2 = y * ∑ k, x k ^ 2 := by
  have e : ∑ k, (W *ᵥ x) k ^ 2 = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by simp [dotProduct, pow_two]
  rw [e, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h]
  simp [dotProduct, Matrix.vecMul_smul, pow_two, Finset.mul_sum, mul_assoc]
end

/-- **The squared rule for any relation**: the squares of what it reads, as a share. -/
noncomputable def born : FarOdds := fun _ _ T v => (total T v : ℝ) / (total T v + total T (opp v))

theorem opp_step {S : Matrix (Fin 2) (Fin 2) ℚ} {z : ℚ} (hz : z ≠ 0) (h : Sᵀ * S = z • 1) (v : Val) :
    opp (S *ᵥ v) = (S.det / z) • (S *ᵥ opp v) ∧ (S.det / z) ^ 2 = 1 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  constructor
  · ext i; fin_cases i <;> simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two] <;> field_simp
    · linear_combination (S 1 1 * v 1) * h00 + (S 1 0 * v 0) * h11 - (S 1 0 * v 1 + S 1 1 * v 0) * h01
    · linear_combination -(S 0 1 * v 1) * h00 - (S 0 0 * v 0) * h11 + (S 0 0 * v 1 + S 0 1 * v 0) * h01
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz), Matrix.det_fin_two]
    linear_combination (S 0 1 * S 0 1 + S 1 1 * S 1 1) * h00 + z * h11 - (S 0 0 * S 0 1 + S 1 0 * S 1 1) * h01

theorem born_relational : Relational born where
  nonneg κ _ T v hT hv := by
    have := total_pos hT hv
    exact div_nonneg (by exact_mod_cast total_nonneg T v) (by exact_mod_cast this.le)
  one κ _ T v hT hv := by
    have p : ((total T v : ℝ) + total T (opp v)) ≠ 0 := by exact_mod_cast (total_pos hT hv).ne'
    have e : total T (opp (opp v)) = total T v := by rw [opp_opp, total_smul]; ring
    simp only [born, e]
    rw [add_comm (total T (opp v) : ℝ), ← add_div, div_self p]
  same κ κ' _ _ _ T T' W S y z v hy hz hW hS hT hv e := by
    have r : ∀ x, total T' (S *ᵥ x) = y * total T x := fun x => by
      simp only [total]
      rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, total_rename hW]
    obtain ⟨o, c⟩ := opp_step hz hS v
    simp only [born]
    rw [o, total_smul, c, one_mul, r, r]
    push_cast
    rw [← mul_add, mul_div_mul_left _ _ (by exact_mod_cast hy)]

/-- The three outcomes together keep the whole. -/
theorem left_total (Q : Three) (v : Val) : ∑ i, total (Q.left i) v = size v * ∑ k, Q.P k k := by
  have g : ∑ i, (Q.joined i)ᵀ * (Q.joined i) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ Q.P := by
    simp only [Q.gram]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Q.total, mul_one, ← Matrix.mul_kronecker_mul, one_mul, Q.P_sq]
  have ent : ∀ n n' k, ∑ i, ∑ m, (Q.joined i) m (n, k) * (Q.joined i) m (n', k) =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) n n' * Q.P k k := fun n n' k => by
    have := congrFun (congrFun g (n, k)) (n', k)
    rw [Matrix.kroneckerMap_apply, Matrix.sum_apply] at this
    simpa only [Matrix.mul_apply (M := (_)ᵀ), Matrix.transpose_apply] using this
  have e : ∀ i, total (Q.left i) v = ∑ k, (v 1 ^ 2 * ∑ m, (Q.joined i) m (0, k) * (Q.joined i) m (0, k)
      - 2 * v 0 * v 1 * ∑ m, (Q.joined i) m (0, k) * (Q.joined i) m (1, k)
      + v 0 ^ 2 * ∑ m, (Q.joined i) m (1, k) * (Q.joined i) m (1, k)) := fun i => by
    rw [total, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Three.left, Matrix.mulVec, dotProduct, Fin.sum_univ_two, equal]
    simp; ring
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ent, ent, ent]
  simp [size]; ring

theorem born_tells : Tells born := by
  intro Q
  have hp : (0 : ℚ) < ∑ k, Q.P k k := by
    obtain ⟨k, hk⟩ := diag_pos Q
    exact Finset.sum_pos' (fun k _ => diag_nonneg Q k) ⟨k, Finset.mem_univ _, hk⟩
  have hpR : (0 : ℝ) < (∑ k, Q.P k k : ℚ) := by exact_mod_cast hp
  refine ⟨fun i => ((∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) : ℚ) : ℝ) / (2 * (∑ k, Q.P k k : ℚ)), fun i => ?_, fun v hv => ?_⟩
  · have : (0 : ℚ) ≤ ∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) := Finset.sum_nonneg fun k _ => by positivity
    have : (0 : ℝ) ≤ (∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) : ℚ) := by exact_mod_cast this
    positivity
  · rw [(even_ends born_relational v hv).1]
    have sv : (size v : ℝ) ≠ 0 := by exact_mod_cast (size_pos hv).ne'
    have e : ∀ i, ((∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) : ℚ) : ℝ) / (2 * (∑ k, Q.P k k : ℚ)) * born _ (Q.left i) v =
        (total (Q.left i) v : ℝ) / (2 * (∑ k, Q.P k k : ℚ) * size v) := fun i => by
      have d := total_opp (Q.left i) v
      have dR : (total (Q.left i) v : ℝ) + total (Q.left i) (opp v) = size v * (∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) : ℚ) := by exact_mod_cast d
      simp only [born]
      rw [dR]
      by_cases z : ((∑ k, (Q.left i k 0 ^ 2 + Q.left i k 1 ^ 2) : ℚ) : ℝ) = 0
      · have a := total_nonneg (Q.left i) v
        have b := total_nonneg (Q.left i) (opp v)
        rw [z, mul_zero] at dR
        have dQ : total (Q.left i) v + total (Q.left i) (opp v) = 0 := by exact_mod_cast dR
        have : total (Q.left i) v = 0 := by linarith
        rw [z, this]; simp
      · field_simp
    simp only [e]
    rw [← Finset.sum_div, ← Rat.cast_sum, left_total]
    push_cast at hpR ⊢
    field_simp

/-- And for a shared port it is the squared rule of `SquaredRule.lean`. -/
theorem born_both (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) : both born u v = squared u v := by
  rw [both, (even_ends born_relational u hu).2]
  have sr : ∀ x, total (row u) x = reads u x ^ 2 := fun x => by simp only [total, Fin.sum_univ_one, row_reads]
  have d : (reads u v : ℝ) ^ 2 + (reads u (opp v) : ℝ) ^ 2 = size u * size v := by
    simp [reads_eq, opp, size]; ring
  have a : (size u : ℝ) ≠ 0 := by exact_mod_cast (size_pos hu).ne'
  have b : (size v : ℝ) ≠ 0 := by exact_mod_cast (size_pos hv).ne'
  simp only [born, sr, squared]
  push_cast
  rw [d]; field_simp

theorem born_zero : ZeroNever (both born) := fun u v hu hv h => by rw [born_both u v hu hv, squared_zero u v hu hv h]

end Distinctions.Same
