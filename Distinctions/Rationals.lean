import Distinctions.TwoSided
import Distinctions.Models
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Integers and rationals from graphs

`Whole` is counts on two sides, closed by `split`. `Fraction` is counts on two sides closed by `polarize`, and
the result on two sides closed by `split`. The second is a field, and is the rationals.
-/

namespace Distinctions

/-- The integers: a count on each side, up to the net. -/
abbrev Whole := Balance Count

/-- The rationals: a rate on each side, up to the net. -/
abbrev Fraction := Balance (Rate Count)

/-- **Every fraction but void has a reciprocal.** -/
theorem fraction_isField : IsField Fraction where
  exists_pair_ne := ⟨0, 1, fun h => Amounts.one_ne_zero (R := Rate Count) (Balance.of_injective h.symm)⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    obtain ⟨r, h | h⟩ := Balance.eq_of_or_neg x
    · have hr : r ≠ 0 := fun e => hx (by rw [h, e, map_zero])
      obtain ⟨s, hs⟩ := Rate.exists_inv hr
      exact ⟨Balance.of s, by rw [h, ← map_mul, hs, map_one]⟩
    · have hr : r ≠ 0 := fun e => hx (by rw [h, e, map_zero, neg_zero])
      obtain ⟨s, hs⟩ := Rate.exists_inv hr
      exact ⟨-Balance.of s, by rw [h, neg_mul_neg, ← map_mul, hs, map_one]⟩

/-- A count, as a fraction. -/
def Count.toFraction : Count →+* Fraction := Balance.of.comp Rate.of

theorem Count.toFraction_injective : Function.Injective Count.toFraction :=
  Balance.of_injective.comp Rate.of_injective

/-! ## The foundation, with nothing borrowed -/

/-- A trade of `d` for `e`, labelled in fractions built from graphs. -/
def tradeLabel (d e : Count) (hd : d ≠ 0) (he : e ≠ 0) : Op → Side → Fraction
  | .split, .here => -d.toFraction
  | .split, .there => d.toFraction
  | .polarize, .here => Balance.of (Rate.mk e d hd)
  | .polarize, .there => Balance.of (Rate.mk d e he)

/-- The trade of `Exchange.lean` is a foundation in these fractions too. -/
theorem trade_foundation (d e : Count) (hd : d ≠ 0) (he : e ≠ 0) :
    Foundation (ring Fraction) (tradeLabel d e hd he) := by
  intro o
  cases o
  · exact neg_add_cancel _
  · change Balance.of _ * Balance.of _ = 1
    rw [← map_mul, Rate.mul_mk, ← map_one Balance.of]
    congr 1
    rw [Rate.one_def, Rate.mk_eq]
    ring

/-! ## Pooling is not adding -/

/-- Two trades thrown together: add what is got and add what is given. -/
def pool (a b c d : Count) : Count × Count := (a + c, b + d)

/-- **Pooling sees the size of a trade.** `1` for `2` and `2` for `4` are one rate, but pooled with `1` for `3`
they give different rates. So pooling is not an operation on rates, and adding has to scale first. -/
theorem pool_sees_size :
    SameClosing (· * ·) ((1, 2) : Count × Count) (2, 4) ∧
    ¬ SameClosing (· * ·) (pool 1 2 1 3) (pool 2 4 1 3) := by
  have key : ∀ m n : ℕ, (m : Count) = n → m = n := fun _ _ h => Count.natCast_bijective.1 h
  refine ⟨by change (1 : Count) * 4 = 2 * 2; norm_num, fun h => ?_⟩
  have h' : ((2 * 7 : ℕ) : Count) = ((3 * 5 : ℕ) : Count) := by
    have : ((1 : Count) + 1) * (4 + 3) = (2 + 1) * (2 + 3) := h
    push_cast
    calc (2 : Count) * 7 = (1 + 1) * (4 + 3) := by norm_num
      _ = (2 + 1) * (2 + 3) := this
      _ = 3 * 5 := by norm_num
  exact absurd (key _ _ h') (by decide)

/-! ## Compared with `ℚ`, after the fact -/

noncomputable instance : Field Fraction := fraction_isField.toField

instance : CharZero Fraction := ⟨fun m n h => by
  rw [← map_natCast Count.toFraction, ← map_natCast Count.toFraction] at h
  exact Count.natCast_bijective.1 (Count.toFraction_injective h)⟩

/-- **These are the rationals**: the ordinary rationals map onto them, one to one, keeping both operations.
Nothing that builds `Fraction` uses this. -/
theorem rat_bijective : Function.Bijective (Rat.castHom Fraction) := by
  refine ⟨(Rat.castHom Fraction).injective, fun x => ?_⟩
  have rate : ∀ r : Rate Count, ∃ q : ℚ, Rat.castHom Fraction q = Balance.of r := by
    intro r
    induction r using Rate.ind with | _ a b hb
    obtain ⟨m, rfl⟩ := Count.natCast_bijective.2 a
    obtain ⟨n, rfl⟩ := Count.natCast_bijective.2 b
    have hn : ((n : Count).toFraction : Fraction) ≠ 0 := fun h =>
      hb (Count.toFraction_injective (h.trans (map_zero _).symm))
    refine ⟨(m : ℚ) / n, ?_⟩
    rw [map_div₀, map_natCast, map_natCast, ← map_natCast Count.toFraction, ← map_natCast Count.toFraction,
      div_eq_iff hn]
    change Balance.of (Rate.of _) = Balance.of _ * Balance.of (Rate.of _)
    rw [← map_mul]
    congr 1
    change Rate.mk _ _ _ = Rate.mk _ _ _ * Rate.mk _ _ _
    rw [Rate.mul_mk, Rate.mk_eq]
    ring
  obtain ⟨r, h | h⟩ := Balance.eq_of_or_neg x
  · obtain ⟨q, hq⟩ := rate r
    exact ⟨q, hq.trans h.symm⟩
  · obtain ⟨q, hq⟩ := rate r
    exact ⟨-q, by rw [map_neg, hq, h]⟩

end Distinctions
