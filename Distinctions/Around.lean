import Distinctions.Turns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Counting zeros by going round them

A polynomial turns as `x` goes round a loop, and how often it turns says how many zeros are inside. This is `Around` in `cott-ledger`. On
each straight side the curve is held by a few points. If they lie to one side of zero, only the ends matter. If not, the side is cut in two.

* **The points hold the curve, and cutting is exact** (`held_curve`, `blend`).
* **Cutting ends exactly when no zero is on the side** (`counted_iff`).
* **The count is right** (`turns_eq`): it is how often the loop goes round each zero, added up, whichever way the loop goes and however often
  it crosses itself.
* **In a box it is the number of zeros inside**, each as often as it is repeated (`box_count`). Cut the box where no zero is, and the counts of the parts
  add up (`inside_cut`), which is how `zeros` finds them all.

Not covered: how the Java decides whether a zero is on the loop, and dividing out what the top and bottom of a fraction share.
-/

set_option linter.unnecessarySeqFocus false

namespace Distinctions.Around

open Complex Real Polynomial Distinctions.Turns

/-! ## Points that hold a curve -/

/-- Points in a row, each moved on by one. -/
def shift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

/-- Between each point and the next, at `t`. -/
def mix (t : ℂ) : Module.End ℂ (ℕ → ℂ) := (1 - t) • 1 + t • shift

theorem mix_apply (t : ℂ) (q : ℕ → ℂ) (k : ℕ) : mix t q k = (1 - t) * q k + t * q (k + 1) := by
  simp [mix, shift, LinearMap.funLeft_apply]

theorem mix_comm (u v : ℂ) : Commute (mix u) (mix v) := by
  have h : Commute (mix u) shift :=
    ((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _)
  exact ((Commute.one_right _).smul_right _).add_right (h.smul_right _)

theorem mix_between (t u v : ℂ) : (1 - t) • mix u + t • mix v = mix ((1 - t) * u + t * v) := by
  simp only [mix]
  module

theorem shift_pow (q : ℕ → ℂ) (i j : ℕ) : (shift ^ i) q j = q (j + i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift ^ i) q (j + 1) = _
    rw [ih]; congr 1; omega

theorem mix_pow (t : ℂ) (m : ℕ) (q : ℕ → ℂ) (j : ℕ) :
    (mix t ^ m) q j = ∑ i ∈ Finset.range (m + 1), t ^ i * (1 - t) ^ (m - i) * m.choose i * q (j + i) := by
  have c : Commute (t • shift) ((1 - t) • (1 : Module.End ℂ (ℕ → ℂ))) := (Commute.one_right _).smul_right _
  rw [mix, add_comm, c.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, smul_pow, one_pow, ← nsmul_eq_mul']
  simp only [mul_smul_comm, mul_one, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shift_pow]
  simp only [nsmul_eq_mul]
  ring

/-- **Going between points that already lie between others is going between those others.** -/
theorem blend {A B C : Module.End ℂ (ℕ → ℂ)} (h : Commute A B) (p q : ℕ → ℂ) (t : ℂ) (m j : ℕ)
    (hq : ∀ i ≤ m, q (j + i) = (C * (A ^ (m - i) * B ^ i)) p 0) :
    (mix t ^ m) q j = (C * ((1 - t) • A + t • B) ^ m) p 0 := by
  have c : Commute (t • B) ((1 - t) • A) := (h.symm.smul_left _).smul_right _
  rw [mix_pow, add_comm ((1 - t) • A), c.add_pow, Finset.mul_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hq i (by have := Finset.mem_range.1 hi; omega), smul_pow, smul_pow, (h.pow_pow (m - i) i).eq,
    ← nsmul_eq_mul' (_ : Module.End ℂ (ℕ → ℂ))]
  simp only [smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  ring

/-- The curve the first `n + 1` points of `p` hold. -/
def curve (n : ℕ) (p : ℕ → ℂ) (t : ℂ) : ℂ := (mix t ^ n) p 0

/-- The points that hold the piece from `u` to `v`. -/
def net (n : ℕ) (p : ℕ → ℂ) (u v : ℂ) (k : ℕ) : ℂ := (mix u ^ (n - k) * mix v ^ k) p 0

/-- The points of the first half, as found by going halfway between neighbours again and again. -/
noncomputable def first (q : ℕ → ℂ) (k : ℕ) : ℂ := (mix (1 / 2) ^ k) q 0

/-- The points of the second half. -/
noncomputable def second (n : ℕ) (q : ℕ → ℂ) (k : ℕ) : ℂ := (mix (1 / 2) ^ (n - k)) q k

variable {n : ℕ} {p q : ℕ → ℂ} {u v : ℂ}

theorem half_way (u v : ℂ) : (1 - 1 / 2 : ℂ) * u + 1 / 2 * v = (u + v) / 2 := by ring

theorem net_first (hq : ∀ k ≤ n, q k = net n p u v k) : ∀ k ≤ n, first q k = net n p u ((u + v) / 2) k := by
  intro k hk
  rw [first, blend (C := mix u ^ (n - k)) (mix_comm u v) p q _ k 0, mix_between, half_way, net]
  intro i hi
  rw [zero_add, hq i (by omega), net, ← mul_assoc, ← pow_add, show n - k + (k - i) = n - i by omega]

theorem net_second (hq : ∀ k ≤ n, q k = net n p u v k) : ∀ k ≤ n, second n q k = net n p ((u + v) / 2) v k := by
  intro k hk
  rw [second, blend (C := mix v ^ k) (mix_comm u v) p q _ (n - k) k, mix_between, half_way, net,
    ((mix_comm _ _).pow_pow _ _).eq]
  intro i hi
  rw [hq (k + i) (by omega), net, ← mul_assoc, ((mix_comm v u).pow_pow k _).eq, mul_assoc, ← pow_add,
    show n - (k + i) = n - k - i by omega]

theorem net_whole : ∀ k, net n p 0 1 k = p k := by
  intro k
  have h0 : mix 0 = 1 := by simp [mix]
  have h1 : mix 1 = shift := by simp [mix]
  simp [net, h0, h1, shift_pow]

theorem net_same (u : ℂ) {k : ℕ} (hk : k ≤ n) : net n p u u k = curve n p u := by
  rw [net, ← pow_add, curve, Nat.sub_add_cancel hk]

theorem net_start : net n p u v 0 = curve n p u := by simp [net, curve]

theorem net_end : net n p u v n = curve n p v := by simp [net, curve]

/-- The curve on a piece, by the points of that piece. -/
theorem curve_net (hq : ∀ k ≤ n, q k = net n p u v k) (t : ℂ) : curve n q t = curve n p ((1 - t) * u + t * v) := by
  rw [curve, blend (C := 1) (mix_comm u v) p q t n 0, mix_between, one_mul, curve]
  intro i hi
  rw [zero_add, one_mul, hq i hi, net]

theorem net_continuous (k : ℕ) : Continuous fun x : ℂ × ℂ => net n p x.1 x.2 k := by
  simp only [net, Module.End.mul_apply, mix_pow]
  fun_prop

theorem curve_continuous : Continuous (curve n p) := by
  unfold curve
  simp only [mix_pow]
  fun_prop

/-- The points for a polynomial with the parts `a`, lowest power first. -/
noncomputable def held (n : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ := ∑ i ∈ Finset.range (n + 1), a i * (k.choose i / n.choose i)

theorem mix_choose (t : ℂ) (m i : ℕ) : (mix t ^ m) (fun k => (k.choose i : ℂ)) 0 = m.choose i * t ^ i := by
  induction m generalizing i with
  | zero => cases i <;> simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases i with
    | zero =>
      have : mix t (fun k => (k.choose 0 : ℂ)) = fun k => (k.choose 0 : ℂ) := by
        funext k; rw [mix_apply]; simp
      rw [this, ih]; simp
    | succ i =>
      have : mix t (fun k => (k.choose (i + 1) : ℂ)) = (fun k => (k.choose (i + 1) : ℂ)) + t • fun k => (k.choose i : ℂ) := by
        funext k; rw [mix_apply]; simp [Nat.choose_succ_succ]; ring
      rw [this, map_add, map_smul, Pi.add_apply, Pi.smul_apply, ih, ih, Nat.choose_succ_succ]
      push_cast; simp only [smul_eq_mul]; ring

/-- **The points hold the polynomial they were made from.** -/
theorem held_curve (n : ℕ) (a : ℕ → ℂ) (t : ℂ) : curve n (held n a) t = ∑ i ∈ Finset.range (n + 1), a i * t ^ i := by
  have e : held n a = ∑ i ∈ Finset.range (n + 1), (a i / n.choose i) • fun k : ℕ => (k.choose i : ℂ) := by
    funext k
    simp only [held, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [curve, e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (n.choose i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by have := Finset.mem_range.1 hi; omega)).ne'
  rw [map_smul, Pi.smul_apply, mix_choose, smul_eq_mul]
  field_simp

/-! ## One side of zero -/

/-- Same direction, at any size. -/
def Faces (x y : ℂ) : Prop := ahead x y = 0 ∧ 0 < x.re * y.re + x.im * y.im

/-- One of the points has all the others ahead of it by less than half a turn. This is the test in the code. -/
def OneSide (n : ℕ) (q : ℕ → ℂ) : Prop :=
  (∀ k ≤ n, q k ≠ 0) ∧ ∃ j ≤ n, ∀ k ≤ n, 0 < ahead (q j) (q k) ∨ Faces (q j) (q k)

theorem oneSide_iff : OneSide n q ↔ ∃ w : ℂ, ∀ k ≤ n, 0 < (w * q k).re := by
  constructor
  · rintro ⟨-, j, -, h⟩
    have key : ∀ k ≤ n, ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < d * ((q j).re * (q k).re + (q j).im * (q k).im) + ahead (q j) (q k) := by
      intro k hk
      rcases h k hk with h | ⟨h, h'⟩
      · have c : Continuous fun d : ℝ => d * ((q j).re * (q k).re + (q j).im * (q k).im) + ahead (q j) (q k) := by fun_prop
        exact (c.tendsto 0).eventually_const_lt (by simpa using h) |>.filter_mono nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with d hd
        rw [h, add_zero]
        exact mul_pos hd h'
    have all := (Set.finite_Iic n).eventually_all.2 key
    obtain ⟨d, hd⟩ := all.exists
    refine ⟨(starRingEnd ℂ) (q j) * (d - I), fun k hk => ?_⟩
    have := hd k hk
    simp only [ahead] at this
    simp
    linarith
  · rintro ⟨w, h⟩
    have sz : ∀ x y : ℂ, ahead (w * x) (w * y) = normSq w * ahead x y := by
      intro x y; simp [ahead, normSq_apply]; ring
    have hw : 0 < normSq w := normSq_pos.2 fun h0 => by simpa [h0] using h 0 (Nat.zero_le n)
    refine ⟨fun k hk h0 => by simpa [h0] using h k hk, ?_⟩
    obtain ⟨j, hj, hm⟩ := (Finset.range (n + 1)).exists_min_image (fun k => (w * q k).im / (w * q k).re) ⟨0, by simp⟩
    have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
    refine ⟨j, hj', fun k hk => ?_⟩
    have m := hm k (Finset.mem_range.2 (by omega))
    rw [div_le_div_iff₀ (h j hj') (h k hk)] at m
    have a0 : 0 ≤ normSq w * ahead (q j) (q k) := by rw [← sz]; simp only [ahead]; linarith
    rcases (nonneg_of_mul_nonneg_right a0 hw).lt_or_eq with a | a
    · exact Or.inl a
    · refine Or.inr ⟨a.symm, ?_⟩
      have z : ahead (w * q j) (w * q k) = 0 := by rw [sz, ← a, mul_zero]
      have e : normSq w * ((q j).re * (q k).re + (q j).im * (q k).im) =
          (w * q j).re * (w * q k).re + (w * q j).im * (w * q k).im := by
        simp [normSq_apply]; ring
      have pj := h j hj'
      have pk := h k hk
      refine pos_of_mul_pos_right (a := normSq w) ?_ hw.le
      rw [e]
      simp only [ahead] at z
      have : 0 ≤ (w * q j).im * (w * q k).im := by
        have : (w * q j).re * ((w * q j).im * (w * q k).im) = (w * q j).im ^ 2 * (w * q k).re := by linear_combination (w * q j).im * z
        exact nonneg_of_mul_nonneg_right (this ▸ by positivity) pj
      positivity

/-- Points to one side hold the curve to that side. -/
theorem curve_side {w : ℂ} (h : ∀ k ≤ n, 0 < (w * q k).re) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < (w * curve n q t).re := by
  have e : (w * curve n q t).re = ∑ i ∈ Finset.range (n + 1), t ^ i * (1 - t) ^ (n - i) * n.choose i * (w * q i).re := by
    rw [curve, mix_pow, Finset.mul_sum, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zero_add, ← re_ofReal_mul]
    congr 1; push_cast; ring
  have s : ∑ i ∈ Finset.range (n + 1), t ^ i * (1 - t) ^ (n - i) * (n.choose i : ℝ) = 1 := by
    rw [← add_pow]; simp
  have nn : ∀ i, 0 ≤ t ^ i * (1 - t) ^ (n - i) * (n.choose i : ℝ) := fun i => by
    have := sub_nonneg.2 h1; positivity
  rw [e]
  have : ∃ i ∈ Finset.range (n + 1), 0 < t ^ i * (1 - t) ^ (n - i) * (n.choose i : ℝ) := by
    by_contra c
    push Not at c
    have := Finset.sum_nonpos c
    linarith
  obtain ⟨i, hi, hp⟩ := this
  have le : ∀ k ∈ Finset.range (n + 1), 0 < (w * q k).re := fun k hk => h k (by have := Finset.mem_range.1 hk; omega)
  exact Finset.sum_pos' (fun k hk => mul_nonneg (nn k) (le k hk).le) ⟨i, hi, mul_pos hp (le i hi)⟩

/-! ## The count -/

open Classical in
/-- Whether the short way from `x` to `y` passes the start, and which way. -/
noncomputable def short (x y : ℂ) : ℤ :=
  if x.im < 0 ∧ 0 ≤ y.im ∧ 0 < ahead x y then 1 else if 0 ≤ x.im ∧ y.im < 0 ∧ ahead x y < 0 then -1 else 0

theorem short_lap {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : arg (y / x) ≠ π) : 2 * π * short x y = lap x + arg (y / x) - lap y := by
  have c := count_swing hx (div_ne_zero hy hx) true
  rw [mul_div_cancel₀ y hx, swing, if_neg h, count, if_neg (fun k => h ((half_iff _).1 k)), mul_div_cancel₀ y hx] at c
  exact c

/-- What the code does with the points of a side: to one side of zero only the ends matter, and otherwise it cuts. -/
inductive Passes (n : ℕ) : (ℕ → ℂ) → ℤ → Prop
  | side {q : ℕ → ℂ} : OneSide n q → Passes n q (short (q 0) (q n))
  | cut {q : ℕ → ℂ} {a b : ℤ} : ¬ OneSide n q → Passes n (first q) a → Passes n (second n q) b → Passes n q (a + b)

/-- While a curve stays to one side of zero, it turns by the short way between its ends. -/
theorem turned {g L : ℝ → ℂ} {G w : ℂ} {u v : ℝ} (huv : u ≤ v) (hL : ContinuousOn L (Set.Icc u v))
    (hg : ∀ t ∈ Set.Icc u v, g t = G * exp (L t)) (hw : ∀ t ∈ Set.Icc u v, 0 < (w * g t).re) :
    (L v).im - (L u).im = arg (g v / g u) ∧ arg (g v / g u) ≠ π := by
  have mu : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
  have mv : v ∈ Set.Icc u v := ⟨huv, le_rfl⟩
  have wG : w * G ≠ 0 := fun h => by
    have := hw u mu; rw [hg u mu, ← mul_assoc, h, zero_mul] at this; simp at this
  have hc : ContinuousOn (fun t => (L t).im - arg (w * g t)) (Set.Icc u v) := by
    refine (continuous_im.comp_continuousOn hL).sub ?_
    have : ContinuousOn (fun t => w * g t) (Set.Icc u v) :=
      (continuousOn_const.mul (continuousOn_const.mul (continuous_exp.comp_continuousOn hL))).congr
        fun t ht => by simp only [hg t ht]; rfl
    exact fun t ht => ContinuousAt.comp_continuousWithinAt (g := arg) (f := fun t => w * g t) (continuousAt_arg (Or.inl (hw t ht))) (this t ht)
  have whole : ∀ t ∈ Set.Icc u v, ∃ k : ℤ, ((L t).im - arg (w * g t)) - ((L u).im - arg (w * g u)) = 2 * π * k := by
    intro t ht
    have ne : ∀ s ∈ Set.Icc u v, w * g s ≠ 0 := fun s hs h => by simpa [h] using hw s hs
    have e : ∀ s ∈ Set.Icc u v, exp (L s - log (w * g s)) = (w * G)⁻¹ := by
      intro s hs
      rw [Complex.exp_sub, exp_log (ne s hs), hg s hs, ← mul_assoc]
      field_simp [Complex.exp_ne_zero]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((e t ht).trans (e u mu).symm)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp [log_im] at this
    linarith
  have same : (L v).im - arg (w * g v) = (L u).im - arg (w * g u) := by
    obtain ⟨k, hk⟩ := whole v mv
    have iv := intermediate_value_uIcc (a := u) (b := v) (by rwa [Set.uIcc_of_le huv])
    rw [Set.uIcc_of_le huv] at iv
    have pp := pi_pos
    have bad : ∀ e : ℤ, (e = 1 ∨ e = -1) → ((L u).im - arg (w * g u)) + e * π ∉
        Set.uIcc ((L u).im - arg (w * g u)) ((L v).im - arg (w * g v)) := by
      intro e he hm
      obtain ⟨t, ht, h⟩ := iv hm
      obtain ⟨j, hj⟩ := whole t ht
      simp only at h
      have : (e : ℝ) * π = 2 * j * π := by linarith
      have : (e : ℝ) = 2 * j := mul_right_cancel₀ pp.ne' this
      have : e = 2 * j := by exact_mod_cast this
      omega
    rcases lt_trichotomy k 0 with h | h | h
    · refine absurd ?_ (bad (-1) (Or.inr rfl))
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [Set.mem_uIcc]; right; push_cast; constructor <;> nlinarith
    · subst h; simp at hk; linarith
    · refine absurd ?_ (bad 1 (Or.inl rfl))
      have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [Set.mem_uIcc]; left; push_cast; constructor <;> nlinarith
  have au := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hw u mu)))
  have av := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hw v mv)))
  have hG : G ≠ 0 := right_ne_zero_of_mul wG
  have q : g v / g u = exp (L v - L u) := by
    rw [hg v mv, hg u mu, Complex.exp_sub]; field_simp [Complex.exp_ne_zero]
  have i : (L v - L u).im = (L v).im - (L u).im := by simp
  have l := log_exp (x := L v - L u) (by rw [i]; linarith) (by rw [i]; linarith)
  have a : arg (g v / g u) = (L v).im - (L u).im := by rw [q, ← log_im, l, i]
  exact ⟨a.symm, by rw [a]; intro h; linarith⟩

theorem side_pos {w : ℂ} (hw : ∀ k ≤ n, 0 < (w * q k).re) {u v : ℝ} (huv : u ≤ v) (hn : ∀ k ≤ n, q k = net n p u v k) :
    ∀ t ∈ Set.Icc u v, 0 < (w * curve n p t).re := by
  intro t ht
  rcases huv.eq_or_lt with e | e
  · have : t = u := le_antisymm (e ▸ ht.2) ht.1
    have := hw 0 (Nat.zero_le n)
    rw [hn 0 (Nat.zero_le n), net_start] at this
    rwa [‹t = u›]
  · have d : 0 < v - u := sub_pos.2 e
    have := curve_side hw (t := (t - u) / (v - u)) (div_nonneg (sub_nonneg.2 ht.1) d.le)
      ((div_le_one d).2 (by linarith [ht.2]))
    rw [curve_net hn] at this
    have e' : (1 - ((t - u) / (v - u) : ℝ)) * (u : ℂ) + ((t - u) / (v - u) : ℝ) * v = t := by
      have : (1 - (t - u) / (v - u)) * u + (t - u) / (v - u) * v = t := by field_simp; ring
      exact_mod_cast this
    rwa [e'] at this

/-- If the cutting ended, the curve is nowhere zero. -/
theorem passes_ne {c : ℤ} (hq : Passes n q c) {u v : ℝ} (huv : u ≤ v) (hn : ∀ k ≤ n, q k = net n p u v k) :
    ∀ t ∈ Set.Icc u v, curve n p t ≠ 0 := by
  induction hq generalizing u v with
  | side hs =>
    obtain ⟨w, hw⟩ := oneSide_iff.1 hs
    exact fun t ht h => by simpa [h] using side_pos hw huv hn t ht
  | cut _ _ _ ia ib =>
    have m : (((u + v) / 2 : ℝ) : ℂ) = ((u : ℂ) + v) / 2 := by push_cast; ring
    intro t ht
    rcases le_total t ((u + v) / 2) with h | h
    · exact ia (u := u) (v := (u + v) / 2) (by linarith) (by rw [m]; exact net_first hn) t ⟨ht.1, h⟩
    · exact ib (u := (u + v) / 2) (v := v) (by linarith) (by rw [m]; exact net_second hn) t ⟨h, ht.2⟩

/-- **Whatever the code counts on a side is what the curve turns there.** -/
theorem passes_lap {c : ℤ} {L : ℝ → ℂ} {G : ℂ} (hq : Passes n q c) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1)
    (hn : ∀ k ≤ n, q k = net n p u v k) (hL : ContinuousOn L (Set.Icc 0 1))
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, curve n p t = G * exp (L t)) :
    2 * π * c = lap (curve n p u) + ((L v).im - (L u).im) - lap (curve n p v) := by
  induction hq generalizing u v with
  | @side q hs =>
    obtain ⟨w, hw⟩ := oneSide_iff.1 hs
    have sub : Set.Icc u v ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc h0 h1
    have pos := side_pos hw huv hn
    obtain ⟨a, b⟩ := turned (g := fun t : ℝ => curve n p t) huv (hL.mono sub) (fun t ht => hg t (sub ht)) pos
    have nz : ∀ t ∈ Set.Icc u v, curve n p t ≠ 0 := fun t ht h => by simpa [h] using pos t ht
    rw [hn 0 (Nat.zero_le n), hn n le_rfl, net_start, net_end, a]
    exact short_lap (nz u ⟨le_rfl, huv⟩) (nz v ⟨huv, le_rfl⟩) b
  | cut _ _ _ ia ib =>
    have m : (((u + v) / 2 : ℝ) : ℂ) = ((u : ℂ) + v) / 2 := by push_cast; ring
    have a := ia (u := u) (v := (u + v) / 2) h0 (by linarith) (by linarith) (by rw [m]; exact net_first hn)
    have b := ib (u := (u + v) / 2) (v := v) (by linarith) (by linarith) h1 (by rw [m]; exact net_second hn)
    push_cast at a b ⊢
    linarith

/-- **Cutting ends**, if the curve is nowhere zero. -/
theorem cuts_end (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, curve n p t ≠ 0) : ∃ c, Passes n p c := by
  obtain ⟨e, he, hmin⟩ : ∃ e > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, e ≤ ‖curve n p t‖ := by
    obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (zero_le_one' ℝ))
      ((curve_continuous (n := n) (p := p)).comp continuous_ofReal).norm.continuousOn
    exact ⟨_, norm_pos_iff.2 (hz t ht), fun s hs => h hs⟩
  obtain ⟨d, hd, near⟩ : ∃ d > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |v - u| < d →
      ∀ k ≤ n, ‖net n p u v k - curve n p u‖ < e := by
    have one : ∀ k ∈ Set.Iic n, ∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |v - u| < d → ‖net n p u v k - curve n p u‖ < e := by
      intro k hk
      have uc := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
        (f := fun x : ℝ × ℝ => net n p x.1 x.2 k) ((net_continuous k).comp (by fun_prop : Continuous fun x : ℝ × ℝ => ((x.1 : ℂ), (x.2 : ℂ)))).continuousOn
      obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.1 uc e he
      filter_upwards [Ioo_mem_nhdsGT hd] with d' hd' u hu v hv huv
      have := h (u, v) ⟨hu, hv⟩ (u, u) ⟨hu, hu⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hd (huv.trans hd'.2))
      rwa [dist_eq_norm, net_same _ hk] at this
    have all := ((Set.finite_Iic n).eventually_all.2 one).and self_mem_nhdsWithin
    obtain ⟨d, h, hd⟩ := all.exists
    exact ⟨d, hd, fun u hu v hv huv k hk => h k hk u hu v hv huv⟩
  have go : ∀ m : ℕ, ∀ q : ℕ → ℂ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → v - u < d * 2 ^ m → (∀ k ≤ n, q k = net n p u v k) →
      ∃ c, Passes n q c := by
    intro m
    induction m with
    | zero =>
      intro q u v h0 huv h1 hs hn
      refine ⟨_, .side (oneSide_iff.2 ⟨(starRingEnd ℂ) (curve n p u), fun k hk => ?_⟩)⟩
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, huv.trans h1⟩
      have l := near u hu v ⟨h0.trans huv, h1⟩ (by rw [abs_of_nonneg (sub_nonneg.2 huv)]; simpa using hs) k hk
      rw [← hn k hk] at l
      have l' := l.trans_le (hmin u hu)
      set z := curve n p u
      have zp : 0 < ‖z‖ := he.trans_le (hmin u hu)
      have s : (starRingEnd ℂ) z * q k = (‖z‖ ^ 2 : ℝ) + (starRingEnd ℂ) z * (q k - z) := by
        rw [mul_sub, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]; ring
      have b := (abs_le.1 (abs_re_le_norm ((starRingEnd ℂ) z * (q k - z)))).1
      rw [norm_mul, RCLike.norm_conj] at b
      rw [s, add_re, ofReal_re]
      nlinarith
    | succ m ih =>
      intro q u v h0 huv h1 hs hn
      by_cases o : OneSide n q
      · exact ⟨_, .side o⟩
      have m' : (((u + v) / 2 : ℝ) : ℂ) = ((u : ℂ) + v) / 2 := by push_cast; ring
      rw [pow_succ] at hs
      obtain ⟨a, ha⟩ := ih (first q) u ((u + v) / 2) h0 (by linarith) (by linarith) (by linarith) (by rw [m']; exact net_first hn)
      obtain ⟨b, hb⟩ := ih (second n q) ((u + v) / 2) v (by linarith) (by linarith) h1 (by linarith) (by rw [m']; exact net_second hn)
      exact ⟨_, .cut o ha hb⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / d) (one_lt_two : (1 : ℝ) < 2)
  refine go m p 0 1 le_rfl zero_le_one le_rfl ?_ fun k _ => by simpa using (net_whole (n := n) (p := p) k).symm
  rw [div_lt_iff₀ hd] at hm
  linarith

/-! ## Straight sides, and the zeros of a polynomial -/

/-- A straight side that misses zero never faces against its start. -/
theorem straight {a b : ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t * (b - a)) / a ∈ slitPlane := by
  have ha : a ≠ 0 := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have e : ∀ t : ℝ, (a + t * (b - a)) / a = 1 + t * (b / a - 1) := fun t => by field_simp
  have h' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t * (b / a - 1) : ℂ) ≠ 0 := fun t ht => by
    rw [← e]; exact div_ne_zero (h t ht) ha
  intro t ht
  rw [e, mem_slitPlane_iff]
  by_contra c
  push Not at c
  obtain ⟨c1, c2⟩ := c
  set z := b / a
  replace c1 : 1 + t * (z.re - 1) ≤ 0 := by simpa using c1
  replace c2 : t = 0 ∨ z.im = 0 := by simpa using c2
  have tp : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; simp at c1; linarith)
  have zi : z.im = 0 := c2.resolve_left tp.ne'
  have zr : z.re < 1 := by nlinarith
  refine h' (1 / (1 - z.re)) ⟨by have := sub_pos.2 zr; positivity, ?_⟩ ?_
  · rw [div_le_one (sub_pos.2 zr)]; nlinarith [ht.2]
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [zi])
    have n0 : 1 - z.re ≠ 0 := (sub_pos.2 zr).ne'
    rw [hz]
    have : 1 + 1 / (1 - z.re) * (z.re - 1) = 0 := by field_simp; ring
    simp only [ofReal_re]
    exact_mod_cast this

/-- Along a straight side, a product of `x - r` turns by what each one does. -/
theorem lift (s : Multiset ℂ) {a b : ℂ} (h : ∀ r ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ≠ r) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (s.map fun r => a + t * (b - a) - r).prod = (s.map fun r => a - r).prod * exp (L t)) ∧
      (L 1).im - (L 0).im = (s.map fun r => arg ((b - r) / (a - r))).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, continuousOn_const, by simp, by simp⟩
  | cons r s ih =>
    obtain ⟨L, c, p, i⟩ := ih fun r' hr' => h r' (Multiset.mem_cons_of_mem hr')
    have miss : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a - r) + t * ((b - r) - (a - r)) ≠ 0 := fun t ht e =>
      h r (Multiset.mem_cons_self r s) t ht (by linear_combination e)
    have ar : a - r ≠ 0 := by simpa using miss 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨fun t => log (((a - r) + t * ((b - r) - (a - r))) / (a - r)) + L t,
      (ContinuousOn.clog (by fun_prop) (straight miss)).add c, fun t ht => ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, p t ht, Multiset.map_cons, Multiset.prod_cons, Complex.exp_add,
        exp_log (div_ne_zero (miss t ht) ar)]
      field_simp
      ring
    · rw [Multiset.map_cons, Multiset.sum_cons, ← i]
      simp [ar, log_im]
      ring

/-- `f` along the side from `a` to `b`. -/
noncomputable def along (f : ℂ[X]) (a b : ℂ) : ℂ[X] := f.comp (C a + X * C (b - a))

/-- The points for `f` along a side. -/
noncomputable def points (n : ℕ) (f : ℂ[X]) (a b : ℂ) : ℕ → ℂ := held n (along f a b).coeff

theorem points_curve {f : ℂ[X]} {a b : ℂ} (hn : (along f a b).natDegree ≤ n) (t : ℂ) :
    curve n (points n f a b) t = f.eval (a + t * (b - a)) := by
  rw [points, held_curve, ← eval_eq_sum_range' (Nat.lt_succ_of_le hn), along, eval_comp]
  simp

/-- No zero of `f` is on the side from `a` to `b`. -/
def Misses (f : ℂ[X]) (a b : ℂ) : Prop := ∀ t ∈ Set.Icc (0 : ℝ) 1, f.eval (a + t * (b - a)) ≠ 0

/-- **A side has a count exactly when no zero is on it.** So a count that was reached needs no other check. -/
theorem counted_iff {f : ℂ[X]} {a b : ℂ} (hn : (along f a b).natDegree ≤ n) :
    Misses f a b ↔ ∃ c, Passes n (points n f a b) c := by
  constructor
  · exact fun hm => cuts_end fun t ht => by rw [points_curve hn]; exact hm t ht
  · rintro ⟨c, hc⟩ t ht
    rw [← points_curve hn]
    exact passes_ne hc zero_le_one (fun k _ => by simpa using (net_whole (n := n) (p := points n f a b) k).symm) t ht

/-- One side, whatever the code finds there. -/
theorem side_lap {f : ℂ[X]} {a b : ℂ} {c : ℤ} (hn : (along f a b).natDegree ≤ n) (hm : Misses f a b)
    (hc : Passes n (points n f a b) c) :
    2 * π * c = lap (f.eval a) + (f.roots.map fun r => arg ((b - r) / (a - r))).sum - lap (f.eval b) := by
  have f0 : f ≠ 0 := by rintro rfl; exact hm 0 ⟨le_rfl, zero_le_one⟩ (by simp)
  have ev : ∀ x, f.eval x = f.leadingCoeff * (f.roots.map fun r => x - r).prod := fun x => by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
    simp [eval_multiset_prod, Multiset.map_map]
  obtain ⟨L, cL, pL, iL⟩ := lift f.roots (a := a) (b := b) fun r hr t ht e => hm t ht (by rw [e]; exact (mem_roots f0).1 hr)
  have := passes_lap (p := points n f a b) (G := f.eval a) hc le_rfl zero_le_one le_rfl
    (fun k _ => by simpa using (net_whole (n := n) (p := points n f a b) k).symm) cL
    (fun t ht => by rw [points_curve hn, ev, pL t ht, ev a, mul_assoc])
  rw [iL, points_curve hn, points_curve hn] at this
  simpa using this

/-- How often a loop with these `m` corners goes round `r`, by signs alone. -/
noncomputable def round (m : ℕ) (c : ℕ → ℂ) (r : ℂ) : ℤ := ∑ i ∈ Finset.range m, short (c i - r) (c (i + 1) - r)

theorem swap (s : Multiset ℂ) (m : ℕ) (g : ℕ → ℂ → ℝ) :
    ∑ i ∈ Finset.range m, (s.map (g i)).sum = (s.map fun r => ∑ i ∈ Finset.range m, g i r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih => simp [Finset.sum_add_distrib, ih]

/-- **The count is right.** Go round any loop of straight sides on which the cutting ends. What the code adds up is how often the loop goes round each
zero of `f`, each as often as it is repeated. -/
theorem turns_eq {f : ℂ[X]} {m : ℕ} {c : ℕ → ℂ} (closed : c m = c 0) {d : ℕ → ℕ} {k : ℕ → ℤ}
    (hd : ∀ i < m, (along f (c i) (c (i + 1))).natDegree ≤ d i)
    (hk : ∀ i < m, Passes (d i) (points (d i) f (c i) (c (i + 1))) (k i)) :
    ∑ i ∈ Finset.range m, k i = (f.roots.map (round m c)).sum := by
  have hm := fun i hi => (counted_iff (hd i hi)).2 ⟨_, hk i hi⟩
  have tele : ∀ g : ℕ → ℝ, g m = g 0 → ∑ i ∈ Finset.range m, (g i - g (i + 1)) = 0 := fun g h => by
    rw [Finset.sum_range_sub', h, sub_self]
  apply of_turns
  have l : 2 * π * ((∑ i ∈ Finset.range m, k i : ℤ) : ℝ) =
      ∑ i ∈ Finset.range m, (f.roots.map fun r => arg ((c (i + 1) - r) / (c i - r))).sum := by
    push_cast
    rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← tele (fun i => lap (f.eval (c i))) (by simp [closed])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [side_lap (hd i this) (hm i this) (hk i this)]
    ring
  have r : ∀ r ∈ f.roots, ∑ i ∈ Finset.range m, arg ((c (i + 1) - r) / (c i - r)) = 2 * π * (round m c r : ℝ) := by
    intro r hr
    have f0 : f ≠ 0 := by rintro rfl; simp at hr
    rw [round]
    push_cast
    rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib,
      ← tele (fun i => lap (c i - r)) (by simp [closed])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have miss : ∀ t ∈ Set.Icc (0 : ℝ) 1, (c i - r) + t * ((c (i + 1) - r) - (c i - r)) ≠ 0 := fun t ht e =>
      hm i hi t ht (by rw [show c i + t * (c (i + 1) - c i) = r by linear_combination e]; exact (mem_roots f0).1 hr)
    have s := straight miss 1 ⟨zero_le_one, le_rfl⟩
    have x0 : c i - r ≠ 0 := by simpa using miss 0 ⟨le_rfl, zero_le_one⟩
    have y0 : c (i + 1) - r ≠ 0 := by simpa using miss 1 ⟨zero_le_one, le_rfl⟩
    have np : arg ((c (i + 1) - r) / (c i - r)) ≠ π := by
      have := (mem_slitPlane_iff_arg.1 s).1
      simpa using this
    have := short_lap x0 y0 np
    linarith
  rw [l, swap, Multiset.map_congr rfl r, Multiset.sum_map_mul_left]
  congr 1
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons r s ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Int.cast_add, ih]

/-! ## A box -/

/-- The corners of a box, in order, and back to the first. -/
def box (x₀ x₁ y₀ y₁ : ℝ) : ℕ → ℂ
  | 1 => ⟨x₁, y₀⟩
  | 2 => ⟨x₁, y₁⟩
  | 3 => ⟨x₀, y₁⟩
  | _ => ⟨x₀, y₀⟩

/-- A box goes once round what is inside it. -/
theorem round_inside {x₀ x₁ y₀ y₁ : ℝ} {r : ℂ} (h1 : x₀ < r.re) (h2 : r.re < x₁) (h3 : y₀ < r.im) (h4 : r.im < y₁) :
    round 4 (box x₀ x₁ y₀ y₁) r = 1 := by
  have a := sub_neg.2 h1
  have b := sub_pos.2 h2
  have c := sub_neg.2 h3
  have d := sub_pos.2 h4
  simp only [round, Finset.sum_range_succ, Finset.sum_range_zero, box, short, ahead, sub_re, sub_im]
  generalize x₀ - r.re = A at *
  generalize x₁ - r.re = B at *
  generalize y₀ - r.im = E at *
  generalize y₁ - r.im = D at *
  have e1 : 0 < B * D - E * B := by nlinarith
  have e2 : ¬ (A * E - D * A < 0) := by nlinarith
  simp [c, d.le, not_le.2 c, not_lt.2 d.le, e1, e2]

/-- And not at all round what is outside. -/
theorem round_outside {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) {r : ℂ}
    (h : r.re < x₀ ∨ x₁ < r.re ∨ r.im < y₀ ∨ y₁ < r.im) : round 4 (box x₀ x₁ y₀ y₁) r = 0 := by
  have h : 0 < x₀ - r.re ∨ x₁ - r.re < 0 ∨ 0 < y₀ - r.im ∨ y₁ - r.im < 0 := by simpa only [sub_pos, sub_neg] using h
  have hx := sub_lt_sub_right hx r.re
  have hy := sub_lt_sub_right hy r.im
  simp only [round, Finset.sum_range_succ, Finset.sum_range_zero, box, short, ahead, sub_re, sub_im]
  generalize x₀ - r.re = A at *
  generalize x₁ - r.re = B at *
  generalize y₀ - r.im = E at *
  generalize y₁ - r.im = D at *
  have r1 : B * D - E * B = B * (D - E) := by ring
  have r2 : A * E - D * A = -(A * (D - E)) := by ring
  have dp := sub_pos.2 hy
  rw [r1, r2]
  simp only [neg_lt_zero, neg_pos, mul_pos_iff_of_pos_right dp, neg_right dp]
  rcases h with h | h | h | h <;> split_ifs <;> first | rfl | (exfalso; grind)

open Classical in
/-- How many zeros of `f` are inside a box, each as often as it is repeated. -/
noncomputable def inside (f : ℂ[X]) (x₀ x₁ y₀ y₁ : ℝ) : ℕ := (f.roots.filter fun r => (x₀ < r.re ∧ r.re < x₁) ∧ y₀ < r.im ∧ r.im < y₁).card

theorem share {a b : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ b) (hb : 0 < b) : ∃ t ∈ Set.Icc (0 : ℝ) 1, t * b = a :=
  ⟨a / b, ⟨div_nonneg h0 hb.le, (div_le_one hb).2 h1⟩, div_mul_cancel₀ a hb.ne'⟩

/-- **In a box the count is the number of zeros inside**, each as often as it is repeated. -/
theorem box_count {f : ℂ[X]} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) {d : ℕ → ℕ} {k : ℕ → ℤ}
    (hd : ∀ i < 4, (along f (box x₀ x₁ y₀ y₁ i) (box x₀ x₁ y₀ y₁ (i + 1))).natDegree ≤ d i)
    (hk : ∀ i < 4, Passes (d i) (points (d i) f (box x₀ x₁ y₀ y₁ i) (box x₀ x₁ y₀ y₁ (i + 1))) (k i)) :
    ∑ i ∈ Finset.range 4, k i = inside f x₀ x₁ y₀ y₁ := by
  have hm := fun i hi => (counted_iff (hd i hi)).2 ⟨_, hk i hi⟩
  rw [turns_eq (m := 4) (c := box x₀ x₁ y₀ y₁) rfl hd hk]
  have on : ∀ r ∈ f.roots, round 4 (box x₀ x₁ y₀ y₁) r = if (x₀ < r.re ∧ r.re < x₁) ∧ y₀ < r.im ∧ r.im < y₁ then 1 else 0 := by
    intro r hr
    have f0 : f ≠ 0 := by rintro rfl; simp at hr
    have root : f.eval r = 0 := (mem_roots f0).1 hr
    split_ifs with h
    · exact round_inside h.1.1 h.1.2 h.2.1 h.2.2
    · refine round_outside hx hy ?_
      by_contra o
      push Not at o
      obtain ⟨o1, o2, o3, o4⟩ := o
      have px := sub_pos.2 hx
      have py := sub_pos.2 hy
      -- Neither inside nor outside, so on a side.
      have : r.re = x₀ ∨ r.re = x₁ ∨ r.im = y₀ ∨ r.im = y₁ := by grind
      rcases this with e | e | e | e
      · obtain ⟨t, ht, h⟩ := share (a := y₁ - r.im) (by linarith) (by linarith) py
        refine hm 3 (by norm_num) t ht ?_
        convert root
        apply Complex.ext <;> simp [box, e] <;> linarith
      · obtain ⟨t, ht, h⟩ := share (a := r.im - y₀) (by linarith) (by linarith) py
        refine hm 1 (by norm_num) t ht ?_
        convert root
        apply Complex.ext <;> simp [box, e] <;> linarith
      · obtain ⟨t, ht, h⟩ := share (a := r.re - x₀) (by linarith) (by linarith) px
        refine hm 0 (by norm_num) t ht ?_
        convert root
        apply Complex.ext <;> simp [box, e] <;> linarith
      · obtain ⟨t, ht, h⟩ := share (a := x₁ - r.re) (by linarith) (by linarith) px
        refine hm 2 (by norm_num) t ht ?_
        convert root
        apply Complex.ext <;> simp [box, e] <;> linarith
  rw [Multiset.map_congr rfl on, inside]
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    split_ifs <;> simp [add_comm]

/-- **Cut a box where no zero is, and the two counts add up.** So the second part never has to be counted, and no zero is lost. The other way of
cutting is the same. -/
theorem inside_cut {f : ℂ[X]} {x₀ x₁ y₀ y₁ x : ℝ} (h0 : x₀ < x) (h1 : x < x₁) (hx : ∀ r ∈ f.roots, r.re = x → r.im ≤ y₀ ∨ y₁ ≤ r.im) :
    inside f x₀ x₁ y₀ y₁ = inside f x₀ x y₀ y₁ + inside f x x₁ y₀ y₁ := by
  unfold inside
  generalize f.roots = s at hx
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have ih := ih fun r' hr' => hx r' (Multiset.mem_cons_of_mem hr')
    have hr := hx r (Multiset.mem_cons_self r s)
    simp only [Multiset.filter_cons, Multiset.card_add, ih]
    split_ifs <;> simp <;> grind

end Distinctions.Around
