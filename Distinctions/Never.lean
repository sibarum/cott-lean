import Distinctions.SquaredRule

/-!
# Why a reading of `0` never occurs

`SquaredRule.lean` assumes that where a shared port reads `0`, the two values never occur together. Here that follows from two plainer statements.

* `Settled`: **what never occurs is settled by the port.** Walk both ends past the same `+` or the same `×`. The port's table is the same as before, up to size
  (`Ports.shared`), so a pair of values that never occurs becomes a pair that never occurs.
* `Something`: **the port rules something out**: at least one pair of values never occurs.

With the same steps at both ends any two different values can be brought to any other two (`moves`), so there are only two kinds of pair, the same and different.
Different values cannot all be ruled out, since one answer has to occur at each end. So what is ruled out is the same value, a reading of `0` (`zero_never`).
Nothing about three outcomes is used.

**Without the rule one number is left open** (`strength`): `F u v = (1 − l · level u v)/4`, with `l` from `−1` to `1`. Each `l` meets the other
assumptions (`strength_odds`, `strength_asks`). `l = 1` is the squared rule, and `l = 0` is no relation at all. If anything is ruled out, `l` is `1` or `−1`
(`all_or_nothing`), and `l = −1`, which rules out opposite values, is not settled by the port (`settled_needed`).

Not explained: why a port rules anything out, that is, why its strength is full.
-/

namespace Distinctions.Never

open Matrix Real Distinctions.Ports Distinctions.Reading Distinctions.SquaredRule CliffordMachine.Fractions

/-- **What never occurs is settled by the port**: the same step past a `+` or a `×` at both ends keeps it so. -/
def Settled (F : Val → Val → ℝ) : Prop := ∀ u v, u ≠ 0 → v ≠ 0 → F u v = 0 →
  (∀ c, F (pastPlus c *ᵥ u) (pastPlus c *ᵥ v) = 0) ∧ ∀ d, d ≠ 0 → F (pastTimes d *ᵥ u) (pastTimes d *ᵥ v) = 0

/-- **The port rules something out.** -/
def Something (F : Val → Val → ℝ) : Prop := ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ F u v = 0

theorem step_ne {S : Matrix (Fin 2) (Fin 2) ℚ} (h : S.det ≠ 0) {u : Val} (hu : u ≠ 0) : S *ᵥ u ≠ 0 :=
  fun e => hu (Matrix.eq_zero_of_mulVec_eq_zero h e)

/-! ## Two kinds of pair -/

section
variable {F : Val → Val → ℝ}

/-- `S` made at both ends keeps what never occurs. -/
def Keeps (F : Val → Val → ℝ) (S : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  S.det ≠ 0 ∧ ∀ u v, u ≠ 0 → v ≠ 0 → F u v = 0 → F (S *ᵥ u) (S *ᵥ v) = 0

theorem Keeps.mul {S T : Matrix (Fin 2) (Fin 2) ℚ} (hS : Keeps F S) (hT : Keeps F T) : Keeps F (S * T) := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hS.1 hT.1, fun u v hu hv h => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact hS.2 _ _ (step_ne hT.1 hu) (step_ne hT.1 hv) (hT.2 u v hu hv h)

variable (H : Settled F)
include H

theorem keeps_plus (c : ℚ) : Keeps F (pastPlus c) := ⟨by simp [pastPlus, Matrix.det_fin_two], fun u v hu hv h => (H u v hu hv h).1 c⟩
theorem keeps_times {d : ℚ} (hd : d ≠ 0) : Keeps F (pastTimes d) :=
  ⟨by simpa [pastTimes, Matrix.det_fin_two] using hd, fun u v hu hv h => (H u v hu hv h).2 d hd⟩

/-- **Steps past `+` and `×` make every step that can be undone.** -/
theorem moves (S : Matrix (Fin 2) (Fin 2) ℚ) (hS : S.det ≠ 0) : Keeps F S := by
  have up : ∀ c, Keeps F !![1, c; 0, 1] := fun c => by
    have := (keeps_plus H c).mul (keeps_plus H 0)
    convert this using 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pastPlus, Matrix.mul_apply, Fin.sum_univ_two]
  have size : ∀ a b, a ≠ 0 → b ≠ 0 → Keeps F !![a, 0; 0, b] := fun a b ha hb => by
    have := (keeps_times H ha).mul (keeps_times H hb)
    convert this using 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pastTimes, Matrix.mul_apply, Fin.sum_univ_two]
  have turn := keeps_times H (one_ne_zero (α := ℚ))
  have down : ∀ c, Keeps F !![1, 0; c, 1] := fun c => by
    have := (turn.mul (up c)).mul turn
    convert this using 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pastTimes, Matrix.mul_apply, Fin.sum_univ_two]
  have main : ∀ T : Matrix (Fin 2) (Fin 2) ℚ, T.det ≠ 0 → T 0 0 ≠ 0 → Keeps F T := fun T hT a => by
    have := ((down (T 1 0 / T 0 0)).mul (size (T 0 0) (T.det / T 0 0) a (div_ne_zero hT a))).mul (up (T 0 1 / T 0 0))
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> field_simp
    ring
  by_cases a : S 0 0 = 0
  · have b : S 1 0 ≠ 0 := by rintro b; exact hS (by rw [Matrix.det_fin_two, a, b]; ring)
    have := turn.mul (main (pastTimes 1 * S) (by rw [Matrix.det_mul]; exact mul_ne_zero turn.1 hS)
      (by simpa [pastTimes, Matrix.mul_apply, Fin.sum_univ_two] using b))
    rwa [← mul_assoc, pastTimes_sq, one_smul, one_mul] at this
  · exact main S hS a
end

/-- **If the port rules anything out, and what it rules out is settled by the port, it is a reading of `0`.** -/
theorem zero_never {F : Val → Val → ℝ} (O : Odds F) (H : Settled F) (h : Something F) : ZeroNever F := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  by_cases r : reads u v = 0
  · -- the same value is ruled out once, so it always is
    intro x y hx hy hr
    have su := (size_pos hu).ne'
    have sx := (size_pos hx).ne'
    have mult : ∀ a b : Val, a ≠ 0 → b ≠ 0 → reads a b = 0 → ∃ k : ℚ, k ≠ 0 ∧ b = k • a := fun a b ha hb e => by
      have sa := (size_pos ha).ne'
      rw [reads_eq] at e
      have q : b = ((a 0 * b 0 + a 1 * b 1) / size a) • a := by
        ext i; fin_cases i <;> simp <;> field_simp <;> simp only [size]
        · linear_combination -a 1 * e
        · linear_combination a 0 * e
      exact ⟨_, fun k0 => hb (by rw [q, k0, zero_smul]), q⟩
    obtain ⟨k, hk, rfl⟩ := mult u v hu hv r
    obtain ⟨l, hl, rfl⟩ := mult x y hx hy hr
    let S : Matrix (Fin 2) (Fin 2) ℚ := !![x 0 * u 0 + x 1 * u 1, x 0 * u 1 - x 1 * u 0; x 1 * u 0 - x 0 * u 1, x 1 * u 1 + x 0 * u 0]
    have hS : S *ᵥ u = size u • x := by
      ext i; fin_cases i <;> simp [S, size, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have dS : S.det ≠ 0 := by
      have : S.det = size x * size u := by simp [S, size, Matrix.det_fin_two]; ring
      rw [this]; exact mul_ne_zero sx su
    have e := (moves H S dS).2 u (k • u) hu hv h
    rw [Matrix.mulVec_smul, hS, smul_smul, O.value_left _ _ _ su hx (smul_ne_zero (mul_ne_zero hk su) hx),
      O.value_right _ _ _ (mul_ne_zero hk su) hx hx] at e
    rw [O.value_right _ _ _ hl hx hx, e]
  · -- if two different values are ruled out, all are, and nothing is left to occur
    exfalso
    have all : ∀ x y : Val, x ≠ 0 → y ≠ 0 → reads x y ≠ 0 → F x y = 0 := fun x y hx hy hr => by
      let S : Matrix (Fin 2) (Fin 2) ℚ := !![x 0 * v 1 - y 0 * u 1, y 0 * u 0 - x 0 * v 0; x 1 * v 1 - y 1 * u 1, y 1 * u 0 - x 1 * v 0]
      have h1 : S *ᵥ u = reads u v • x := by
        ext i; fin_cases i <;> simp [S, reads_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have h2 : S *ᵥ v = reads u v • y := by
        ext i; fin_cases i <;> simp [S, reads_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have dS : S.det ≠ 0 := by
        have : S.det = reads x y * reads u v := by simp [S, reads_eq, Matrix.det_fin_two]; ring
        rw [this]; exact mul_ne_zero hr r
      have e := (moves H S dS).2 u v hu hv h
      rwa [h1, h2, O.value_left _ _ _ r hx (smul_ne_zero r hy), O.value_right _ _ _ r hx hy] at e
    have a : (![1, 0] : Val) ≠ 0 := ne_of_size (by norm_num [size])
    have b : (![1, 1] : Val) ≠ 0 := ne_of_size (by norm_num [size])
    have t := O.one _ _ a b
    rw [all _ _ a b (by norm_num [reads_eq]), all _ _ a (opp_ne b) (by norm_num [reads_eq, opp]),
      all _ _ (opp_ne a) b (by norm_num [reads_eq, opp]), all _ _ (opp_ne a) (opp_ne b) (by norm_num [reads_eq, opp])] at t
    norm_num at t

/-- **The squared rule, from a port that rules something out.** -/
theorem squared_rule_of_port {F : Val → Val → ℝ} (O : Odds F) (H : Settled F) (h : Something F) (A : Asks F) (u v : Val) (hu : u ≠ 0) (hv : v ≠ 0) :
    F u v = (reads u v : ℝ) ^ 2 / (2 * size u * size v) := squared_rule O (zero_never O H h) A u v hu hv

theorem reads_step (S : Matrix (Fin 2) (Fin 2) ℚ) (u v : Val) : reads (S *ᵥ u) (S *ᵥ v) = S.det * reads u v := by
  simp [reads_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- The squared rule meets both. -/
theorem squared_settled : Settled squared ∧ Something squared := by
  refine ⟨fun u v hu hv h => ?_, ![1, 0], ![1, 0], at_zero.1, at_zero.1, squared_zero _ _ at_zero.1 at_zero.1 (by simp [reads_eq])⟩
  have a : (size u : ℝ) ≠ 0 := by exact_mod_cast (size_pos hu).ne'
  have b : (size v : ℝ) ≠ 0 := by exact_mod_cast (size_pos hv).ne'
  have r : reads u v = 0 := by
    rw [squared, div_eq_zero_iff] at h
    have := h.resolve_right (by positivity)
    exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 this
  exact ⟨fun c => by simp [squared, reads_step, r], fun d _ => by simp [squared, reads_step, r]⟩

/-! ## Without the rule -/

section
variable {F : Val → Val → ℝ} (O : Odds F)
include O

theorem corr_half {x : ℝ} (h : Frac x) : corr F (x + π) = -corr F x := by
  obtain ⟨v, hv⟩ := exists_at h
  have := (half O _ v at_zero.1 hv.1).1
  rw [corr_at O hv, corr_at O hv.opp]; linarith

/-- What one question says when equal settings have the correlation `l`, not `1`. -/
theorem any_level (A : Asks F) {φ : ℝ} (hφ : Frac φ) (h1 : cos φ ≤ 0) (h2 : 0 ≤ sin φ) :
    (corr F 0 = 0 → corr F φ = 0) ∧ (corr F 0 ≠ 0 → corr F (2 * φ) * corr F 0 = 2 * corr F φ ^ 2 - corr F 0 ^ 2) := by
  have hφ' := hφ
  obtain ⟨u, v, hu, hv⟩ := hφ
  have one : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = 1 := by rw [← hu, ← hv]; exact cos_sq_add_sin_sq φ
  have oneQ : u ^ 2 + v ^ 2 = 1 := by exact_mod_cast one
  have u0 : u ≤ 0 := by rw [hu] at h1; exact_mod_cast h1
  have v0 : 0 ≤ v := by rw [hv] at h2; exact_mod_cast h2
  have hd : 0 < 1 - u := by linarith
  have hdR : (0 : ℝ) < 1 - u := by exact_mod_cast hd
  have key : 1 + (v / (1 - u)) ^ 2 = 2 / (1 - u) := by field_simp; linear_combination oneQ
  have keyR : 1 + ((v : ℝ) / (1 - u)) ^ 2 = 2 / (1 - u) := by exact_mod_cast key
  obtain ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, H⟩ := keeps_even O A (c := v / (1 - u)) (φ := φ) (by positivity)
    (by rw [div_le_one hd]; nlinarith)
    (by push_cast
        rw [show -(1 - ((v : ℝ) / (1 - u)) ^ 2) = (1 + ((v : ℝ) / (1 - u)) ^ 2) - 2 by ring, keyR, hu]
        field_simp; ring)
    (by push_cast; rw [keyR, hv]; field_simp)
  have hev := corr_even O
  have a := H 0 frac_zero
  have b := H φ hφ'
  have c := H (-φ) hφ'.neg
  rw [zero_sub, zero_add, hev] at a
  rw [sub_self, ← two_mul] at b
  rw [show -φ - φ = -(2 * φ) by ring, neg_add_cancel, hev, hev] at c
  constructor
  · intro z
    rw [z] at a b
    rcases (add_nonneg p₂ p₃).lt_or_eq with h | h
    · exact (mul_eq_zero.1 (show (t₂ + t₃) * corr F φ = 0 by linear_combination a)).resolve_left h.ne'
    · have e2 : t₂ = 0 := by linarith
      have e3 : t₃ = 0 := by linarith
      have e1 : t₁ = 1 := by linarith
      rw [e1, e2, e3] at b; linarith
  · intro z
    have hT : t₂ + t₃ ≠ 0 := by
      intro h
      have e1 : t₁ = 1 := by linarith
      exact z (by rw [e1] at a; linear_combination a - corr F φ * h)
    apply mul_left_cancel₀ hT
    linear_combination corr F 0 * b + corr F 0 * c - 2 * corr F φ * a

/-- Every fractional angle comes down to one past a right angle. -/
theorem every_level (A : Asks F) {x : ℝ} (hx : Frac x) :
    (corr F 0 = 0 → corr F x = 0) ∧ (corr F 0 ≠ 0 → corr F (2 * x) * corr F 0 = 2 * corr F x ^ 2 - corr F 0 ^ 2) := by
  have up : ∀ y, Frac y → cos y ≤ 0 →
      (corr F 0 = 0 → corr F y = 0) ∧ (corr F 0 ≠ 0 → corr F (2 * y) * corr F 0 = 2 * corr F y ^ 2 - corr F 0 ^ 2) := by
    intro y hy hc
    rcases le_total 0 (sin y) with h | h
    · exact any_level O A hy hc h
    · have := any_level O A hy.neg (by rwa [cos_neg]) (by rw [sin_neg]; linarith)
      rwa [corr_even O, show 2 * -y = -(2 * y) by ring, corr_even O] at this
  rcases le_total (cos x) 0 with h | h
  · exact up x hx h
  · have := up (x + π) hx.add_pi (by rw [cos_add_pi]; linarith)
    rwa [corr_half O hx, neg_eq_zero, neg_sq, corr_congr O (x := 2 * (x + π)) (y := 2 * x) (by rw [mul_add, cos_add_two_pi])
      (by rw [mul_add, sin_add_two_pi])] at this

/-- No setting is more certain than equal ones. -/
theorem most_certain (A : Asks F) (z : corr F 0 ≠ 0) (x : ℝ) : |corr F x / corr F 0| ≤ 1 := by
  by_cases hx : Frac x
  swap
  · rw [corr, dif_neg hx]; simp
  by_contra hc
  push Not at hc
  set e : ℕ → ℝ := fun n => corr F (2 ^ n * x) / corr F 0 with he
  have fr : ∀ n : ℕ, Frac (2 ^ n * x) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc]; exact ih.double
  have step : ∀ n, e (n + 1) = 2 * e n ^ 2 - 1 := fun n => by
    have := (every_level O A (fr n)).2 z
    simp only [he]
    rw [pow_succ, mul_comm (2 ^ n : ℝ) 2, mul_assoc]
    generalize corr F (2 * (2 ^ n * x)) = q at this ⊢
    field_simp; linarith
  have first : 1 < e 1 := by
    have h0 : 1 < |e 0| := by simpa [he] using hc
    rw [step 0, ← sq_abs]; nlinarith
  have grow : ∀ n : ℕ, 1 + 2 ^ n * (e 1 - 1) ≤ e (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have p : 0 ≤ 2 ^ n * (e 1 - 1) := by have : 0 < e 1 - 1 := by linarith
                                           positivity
      have q : 1 ≤ e (n + 1) := by linarith
      rw [step (n + 1), pow_succ]; nlinarith [sq_nonneg (e (n + 1) - 1)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |corr F 0| / (e 1 - 1)) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (by linarith)] at hn
  have b : e (n + 1) ≤ 1 / |corr F 0| := by
    refine (le_abs_self _).trans ?_
    simp only [he]; rw [abs_div]
    exact div_le_div_of_nonneg_right (corr_bound O _) (abs_nonneg _)
  linarith [grow n]

/-- **Without the rule one number is left open**: the strength `l` of the relation. -/
theorem strength (A : Asks F) : ∃ l : ℝ, |l| ≤ 1 ∧ ∀ u v, u ≠ 0 → v ≠ 0 → F u v = (1 - l * level u v) / 4 := by
  refine ⟨corr F 0, corr_bound O 0, fun u v hu hv => ?_⟩
  obtain ⟨x, hx⟩ := exists_angle hu
  obtain ⟨y, hy⟩ := exists_angle hv
  have fr : Frac (y - x) := by
    obtain ⟨a, b, ha, hb⟩ := hx.frac
    obtain ⟨c, d, hc, hd⟩ := hy.frac
    exact ⟨c * a + d * b, d * a - c * b, by rw [cos_sub, ha, hb, hc, hd]; push_cast; ring, by rw [sin_sub, ha, hb, hc, hd]; push_cast; ring⟩
  -- the squared rule has the cosine as its level
  have lev : (level u v : ℝ) = cos (y - x) := by
    have r := squared_level u v hu hv
    have s := between squared_odds hx hy
    have zero : corr squared 0 = 1 := by
      rw [corr_at squared_odds at_zero, squared_zero _ _ at_zero.1 at_zero.1 (by simp [reads_eq])]; ring
    have := fractions_enough (E := corr squared) (corr_even squared_odds)
      (fun x => corr_congr squared_odds (by rw [cos_add_two_pi]) (by rw [sin_add_two_pi])) zero (corr_bound squared_odds)
      (fun c φ h0 h1 hc hs => keeps_even squared_odds squared_asks h0 h1 hc hs) fr
    rw [← this]; linarith
  rw [between O hx hy, lev]
  congr 2
  by_cases z : corr F 0 = 0
  · rw [(every_level O A fr).1 z, z, zero_mul]
  · have := fractions_enough (E := fun x => corr F x / corr F 0) (fun x => by simp only [corr_even O])
      (fun x => by simp only [corr_congr O (x := x + 2 * π) (y := x) (by rw [cos_add_two_pi]) (by rw [sin_add_two_pi])]) (div_self z)
      (most_certain O A z)
      (fun c φ h0 h1 hc hs => by
        obtain ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, H⟩ := keeps_even O A h0 h1 hc hs
        exact ⟨t₁, t₂, t₃, p₁, p₂, p₃, hs, fun β hβ => by have := H β hβ; field_simp; linarith⟩) fr
    rw [← this]; field_simp

/-- **If anything is ruled out, the relation has full strength**, one way or the other. -/
theorem all_or_nothing (A : Asks F) (h : Something F) :
    (∀ u v, u ≠ 0 → v ≠ 0 → F u v = (1 - level u v) / 4) ∨ ∀ u v, u ≠ 0 → v ≠ 0 → F u v = (1 + level u v) / 4 := by
  obtain ⟨l, hl, H⟩ := strength O A
  obtain ⟨u, v, hu, hv, h⟩ := h
  rw [H u v hu hv] at h
  have b := level_bound u v hu hv
  have b1 : (-1 : ℝ) ≤ level u v := by exact_mod_cast b.1
  have b2 : (level u v : ℝ) ≤ 1 := by exact_mod_cast b.2
  have l1 := abs_le.1 hl
  have : l = 1 ∨ l = -1 := by
    rcases le_total 0 l with p | p
    · left; nlinarith
    · right; nlinarith
  rcases this with rfl | rfl
  · left; intro u v hu hv; rw [H u v hu hv]; ring
  · right; intro u v hu hv; rw [H u v hu hv]; ring
end

/-- Every strength from `−1` to `1` gives good frequencies. -/
theorem strength_odds {l : ℝ} (hl : |l| ≤ 1) : Odds (fun u v => (1 - l * level u v) / 4) :=
  odds_of_level (fun x => l * x) (fun x => by ring) (fun x a b => by
    calc l * x ≤ |l * x| := le_abs_self _
      _ = |l| * |x| := abs_mul _ _
      _ ≤ 1 := mul_le_one₀ hl (abs_nonneg _) (abs_le.2 ⟨a, b⟩))

/-- And three outcomes send no message, whatever the strength. -/
theorem strength_asks {l : ℝ} (hl : |l| ≤ 1) : Asks (fun u v => (1 - l * level u v) / 4) := by
  intro Q
  refine ⟨fun i v => (Q.w i * size (Q.u i) : ℚ) * ((1 - l * level (Q.u i) v) / 4), fun i v hv => ?_, fun x v hx hv => ?_, fun i => ⟨_, fun v _ => rfl⟩⟩
  · have : (0 : ℝ) ≤ (Q.w i * size (Q.u i) : ℚ) := by exact_mod_cast (mul_pos (Q.weights.1 i) (size_pos (Q.u_ne i))).le
    exact mul_nonneg this ((strength_odds hl).nonneg _ _ (Q.u_ne i) hv)
  · have h := (half (strength_odds hl) x v hx hv).2
    rw [h]
    obtain ⟨a, b⟩ := Q.level_sum v
    have sv := (size_pos hv).ne'
    have e : ∑ i, Q.w i * size (Q.u i) * level (Q.u i) v = 0 := by
      have : ∀ i, Q.w i * size (Q.u i) * level (Q.u i) v = Q.w i * size (Q.u i) - 2 / size v * (Q.w i * reads (Q.u i) v ^ 2) := fun i => by
        have := (size_pos (Q.u_ne i)).ne'
        simp only [level]; field_simp
      simp only [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, a, b]; field_simp; ring
    have a' : ((∑ i, Q.w i * size (Q.u i) : ℚ) : ℝ) = 2 := by rw [a]; norm_num
    have e' : ((∑ i, Q.w i * size (Q.u i) * level (Q.u i) v : ℚ) : ℝ) = 0 := by rw [e]; norm_num
    simp only [Fin.sum_univ_three] at a' e' ⊢
    push_cast at a' e' ⊢
    linear_combination a' / 4 - l / 4 * e'

/-- **`Something` cannot be left out**: a relation of half the strength meets everything else. -/
theorem something_needed : ∃ F, Odds F ∧ Asks F ∧ Settled F ∧ ¬ ZeroNever F := by
  refine ⟨_, strength_odds (l := 1 / 2) (by norm_num [abs_le]), strength_asks (by norm_num [abs_le]), fun u v hu hv h => ?_, fun h => ?_⟩
  · have b := (level_bound u v hu hv).2
    have : (level u v : ℝ) ≤ 1 := by exact_mod_cast b
    simp only at h; linarith
  · have := h ![1, 0] ![1, 0] at_zero.1 at_zero.1 (by simp [reads_eq])
    norm_num [level, reads_eq] at this

/-- **`Settled` cannot be left out**: ruling out opposite values meets everything else. -/
theorem settled_needed : ∃ F, Odds F ∧ Asks F ∧ Something F ∧ ¬ ZeroNever F := by
  refine ⟨_, strength_odds (l := -1) (by norm_num), strength_asks (by norm_num), ⟨![1, 0], ![0, 1], at_zero.1, ne_of_size (by norm_num [size]), ?_⟩, fun h => ?_⟩
  · norm_num [level, reads_eq, size]
  · have := h ![1, 0] ![1, 0] at_zero.1 at_zero.1 (by simp [reads_eq])
    norm_num [level, reads_eq] at this

end Distinctions.Never
