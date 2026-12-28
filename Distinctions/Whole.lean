import Mathlib.Tactic

/-!
# A whole that is the same in both views is a sum of squares

A pair `(p, q)` can also be seen as `(p + q, p - q)`. As ratios `p/q`, the second view swaps the values `0, 1/0` with `-1, 1`.
Give each part a weight `w` that depends on that part only, and call the sum of the two weights the whole.

* **If the whole is the same in both views up to one fixed factor, weights are squares** (`weight_square`): `w x = x² · w 1` for every fraction `x`,
  unless `w` is the same everywhere. No power, angle or smoothness is assumed.
* **So a part has the share `p² / (p² + q²)`** (`share_square`).
* **No other power will do** (`only_square`): with `w x = x^k`, whole `k`, the whole keeps one factor only for `k = 2`, or for `k = 0`, where every
  weight is `1`.

This is the parallelogram law, which among the `p`-norms only the `2`-norm satisfies, for a single function of one variable. What is not proved is that
the whole should be the same in both views. The other powers go through if the whole is measured anew in each view.
-/

namespace Distinctions.Whole

/-- The whole of a pair is the same in both views, up to the factor `c`. -/
def SameWhole (w : ℚ → ℚ) (c : ℚ) : Prop :=
  ∀ p q, w (p + q) + w (p - q) = c * (w p + w q)

/-- The weight of a whole multiple, by induction two steps at a time. -/
theorem weight_multiple {w : ℚ → ℚ} (h0 : w 0 = 0)
    (h : SameWhole w 2) (x : ℚ) :
    ∀ n : ℕ, w (n * x) = n ^ 2 * w x ∧ w ((n + 1 : ℕ) * x) = (n + 1 : ℕ) ^ 2 * w x := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨b, ?_⟩
    have e := h (((k + 1 : ℕ) : ℚ) * x) x
    have e1 : ((k + 1 : ℕ) : ℚ) * x + x = ((k + 1 + 1 : ℕ) : ℚ) * x := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℚ) * x - x = (k : ℚ) * x := by push_cast; ring
    rw [e1, e2, a, b] at e
    push_cast at e ⊢
    linarith

/-- **A weight that keeps the whole is the same everywhere, or a multiple of the square.** -/
theorem weight_square {w : ℚ → ℚ} {c : ℚ}
    (h : SameWhole w c) :
    (∀ x, w x = w 0) ∨ (∀ x, w x = x ^ 2 * w 1) := by
  by_cases h0 : w 0 = 0
  · by_cases hz : ∀ x, w x = 0
    · left; intro x; rw [hz x, h0]
    · right
      push Not at hz
      obtain ⟨m, hm⟩ := hz
      have hc : c = 2 := by
        have e := h m 0
        simp only [add_zero, sub_zero, h0] at e
        have : (c - 2) * w m = 0 := by linarith
        rcases mul_eq_zero.mp this with t | t
        · linarith
        · exact absurd t hm
      subst hc
      have even : ∀ x, w (-x) = w x := by
        intro x
        have e := h 0 x
        simp only [zero_add, zero_sub, h0] at e
        linarith
      have nonneg : ∀ x : ℚ, 0 ≤ x → w x = x ^ 2 * w 1 := by
        intro x hx
        have d : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
        have a := (weight_multiple h0 h x x.den).1
        have b := (weight_multiple h0 h 1 x.num.toNat).1
        have nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
        have cast : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
          exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg nn)
        have key : (x.den : ℚ) * x = x.num := by
          rw [mul_comm]; exact Rat.mul_den_eq_num x
        rw [key] at a
        rw [mul_one, cast] at b
        rw [b, ← key] at a
        have : (x.den : ℚ) ^ 2 * (w x - x ^ 2 * w 1) = 0 := by linear_combination -a
        rcases mul_eq_zero.mp this with t | t
        · exact absurd t (pow_ne_zero 2 d)
        · linarith
      intro x
      rcases le_total 0 x with p | p
      · exact nonneg x p
      · have := nonneg (-x) (by linarith)
        rw [even] at this
        rw [this]; ring
  · left
    have e := h 0 0
    simp only [add_zero, sub_zero] at e
    have hc : c = 1 := by
      have : (c - 1) * w 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with t | t
      · linarith
      · exact absurd t h0
    intro x
    have e := h x 0
    simp only [add_zero, sub_zero, hc] at e
    linarith

/-- **A part's share of the whole is its square over the sum of the squares**, unless every weight is the same. -/
theorem share_square {w : ℚ → ℚ} {c : ℚ} (h : SameWhole w c) (hw : ∃ x, w x ≠ w 0) (p q : ℚ) :
    w p / (w p + w q) = p ^ 2 / (p ^ 2 + q ^ 2) := by
  rcases weight_square h with hc | hs
  · obtain ⟨x, hx⟩ := hw
    exact absurd (hc x) hx
  · have h1 : w 1 ≠ 0 := by
      intro h1
      obtain ⟨x, hx⟩ := hw
      exact hx (by rw [hs x, hs 0, h1]; ring)
    rw [hs p, hs q, ← add_mul, mul_div_mul_right _ _ h1]

/-- **Among whole powers only the square keeps the whole**, and the power `0`, which gives every part the weight `1`. -/
theorem only_square {k : ℕ} {c : ℚ} (h : SameWhole (fun x => x ^ k) c) : k = 0 ∨ k = 2 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inl hk
  · right
    have a := h 1 0
    have b := h 1 1
    norm_num [hk.ne'] at a b
    have e : (2 : ℚ) ^ k = 2 ^ 2 := by rw [b, ← a]; norm_num
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e)

end Distinctions.Whole
