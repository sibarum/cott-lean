import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

/-!
# In a value, `x - x` erases

A number is written as a difference, `Written`, and nothing in it cancels. Its value is an ordinary whole number, where `x - x`
is `0`. When a cancelling is carried out, a **zero that counts**, `zero`, is written in its place: `x - x` becomes
`x * zero`. `Kept` holds sums of such terms, sorted by how many zeros were multiplied into each: a list.

* **Every law holds, and values never disagree** (`value`, `value_unfold`). `(x - x) + 5` has the value `5`, and beside it the
  `x` (`erased_and_five`). Adding can always be undone (`add_undo`).
* **`2 = 1` does not come back** (`two_ne_one`), because the zero that counts has no inverse (`zero_no_inverse`).
* **Carrying a cancelling out keeps more than writing it down.** As written, `x * (1 - 1)` forgets the sign of `x`
  (`written_forgets`), and two zeros multiplied look like twice one of them (`two_zeros_written`). Multiplied by a zero that
  counts, everything comes back (`zero_undo`), and the two zeros stay two (`two_zeros_kept`).
* **So the zero that counts must not be called equal to `1 - 1`.** Then two zeros multiplied are twice one again
  (`if_equal`), and an inverse for it would make it `2` (`if_inverse`). It stands for a cancelling, one way.
* **The list is needed**: `x` of one zero and `y` of two is no single term (`needs_a_list`).
-/

namespace Distinctions.Erasing

open Polynomial

/-- `up - down`, as written. -/
@[ext] structure Written where
  up : ℕ
  down : ℕ

namespace Written

instance : Zero Written := ⟨0, 0⟩
instance : One Written := ⟨1, 0⟩
instance : Add Written := ⟨fun v w => ⟨v.up + w.up, v.down + w.down⟩⟩
instance : Mul Written := ⟨fun v w => ⟨v.up * w.up + v.down * w.down, v.up * w.down + v.down * w.up⟩⟩

@[simp] theorem zero_up : (0 : Written).up = 0 := rfl
@[simp] theorem zero_down : (0 : Written).down = 0 := rfl
@[simp] theorem one_up : (1 : Written).up = 1 := rfl
@[simp] theorem one_down : (1 : Written).down = 0 := rfl
@[simp] theorem add_up (v w : Written) : (v + w).up = v.up + w.up := rfl
@[simp] theorem add_down (v w : Written) : (v + w).down = v.down + w.down := rfl
@[simp] theorem mul_up (v w : Written) : (v * w).up = v.up * w.up + v.down * w.down := rfl
@[simp] theorem mul_down (v w : Written) : (v * w).down = v.up * w.down + v.down * w.up := rfl

/-- Differences as written obey every law of adding and multiplying. None has an opposite: `x - x` is not `0`. -/
instance : CommSemiring Written where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  nsmul := nsmulRec

instance : IsCancelAdd Written where
  add_left_cancel v w w' h := by
    have h₁ := congrArg up h; have h₂ := congrArg down h
    simp only [add_up, add_down] at h₁ h₂
    ext <;> omega
  add_right_cancel v w w' h := by
    have h₁ := congrArg up h; have h₂ := congrArg down h
    simp only [add_up, add_down] at h₁ h₂
    ext <;> omega

/-- `-1`, as `0 - 1`. -/
def less : Written := ⟨0, 1⟩

theorem less_less : less * less = 1 := by ext <;> simp [less]

/-- What it comes to. Here `x - x` is `0`. -/
def value : Written →+* ℤ where
  toFun v := v.up - v.down
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp only [add_up, add_down]; push_cast; ring
  map_mul' _ _ := by simp only [mul_up, mul_down]; push_cast; ring

theorem value_apply (v : Written) : value v = v.up - v.down := rfl

/-- `x - x` erases. -/
theorem value_self (x : Written) : value (x + less * x) = 0 := by
  rw [map_add, map_mul, show value less = -1 by simp [value_apply, less]]; ring

end Written

open Written

/-- What is written, with zeros that count: a list of what stands with no zero, with one, with two multiplied, and so on. -/
abbrev Kept := Written[X]

/-- The zero that counts. `C x * zero` is what is left of `x - x`. -/
noncomputable def zero : Kept := X

/-- The value of what stands with no zero. All the rest is residue. -/
noncomputable def value : Kept →+* ℤ := eval₂RingHom Written.value 0

/-- Writes every zero out again as `1 - 1`. -/
noncomputable def unfold : Kept →+* Written := eval₂RingHom (.id _) (1 + less)

@[simp] theorem value_C (x : Written) : value (C x) = Written.value x := by simp [value]
@[simp] theorem value_zero : value zero = 0 := by simp [value, zero]
@[simp] theorem unfold_C (x : Written) : unfold (C x) = x := by simp [unfold]
@[simp] theorem unfold_zero : unfold zero = 1 + less := by simp [unfold, zero]

/-- **Values never disagree**, whether zeros are written out or counted. -/
theorem value_unfold (p : Kept) : Written.value (unfold p) = value p := by
  have : Written.value.comp unfold = value := by
    refine Polynomial.ringHom_ext (fun x => by simp) ?_
    change Written.value (unfold zero) = value zero
    rw [unfold_zero, value_zero]
    simpa using value_self 1
  exact congrArg (· p) this

/-- What a number is: what stands with no zero, and a residue. -/
theorem parts (p : Kept) : p = p.divX * zero + C (p.coeff 0) ∧ value p = Written.value (p.coeff 0) := by
  have h : p = p.divX * zero + C (p.coeff 0) := (divX_mul_X_add p).symm
  refine ⟨h, ?_⟩
  conv_lhs => rw [h]
  simp

/-- Carrying out `x - x` changes no value, and written out again it is what it was. -/
theorem cancel (x : Written) : unfold (C x * zero) = x + less * x ∧ value (C x * zero) = 0 := by
  simp only [map_mul, unfold_C, unfold_zero, value_zero, mul_zero, and_true]
  ring

/-- **`(x - x) + 5`**: the value is `5`, and the `x` is kept with one zero. -/
theorem erased_and_five (x : Written) : value (C x * zero + 5) = 5 ∧ (C x * zero + 5 : Kept).coeff 1 = x := by
  constructor
  · rw [map_add, map_mul, value_zero, mul_zero, zero_add, map_ofNat]
  · have : (5 : Kept) = C 5 := (map_ofNat C 5).symm
    rw [this, zero, coeff_add, coeff_C_mul_X, coeff_C]; simp

/-- **Adding can be undone** by whoever knows one side, whatever has cancelled. -/
theorem add_undo {p p' q : Kept} (h : p + q = p' + q) : p = p' := by
  ext1 n
  have := congrArg (coeff · n) h
  simpa only [coeff_add, add_left_inj] using this

/-! ### No collapse -/

theorem two_ne_one : (2 : Kept) ≠ 1 := fun h => by
  have := congrArg value h
  rw [map_ofNat, map_one] at this
  norm_num at this

/-- In a value `0` is just `0`, so nothing undoes the zero that counts. -/
theorem zero_no_inverse (p : Kept) : p * zero ≠ 1 := fun h => by
  have := congrArg value h
  rw [map_mul, value_zero, mul_zero, map_one] at this
  exact zero_ne_one this

/-! ### Carrying it out keeps more -/

/-- As written, `7 * (1 - 1)` and `-7 * (1 - 1)` are both `7 - 7`. -/
theorem written_forgets (x : Written) : x * (1 + less) = (less * x) * (1 + less) := by
  have := less_less
  calc x * (1 + less) = x * less + x * 1 := by ring
    _ = x * less + x * (less * less) := by rw [this]
    _ = _ := by ring

/-- **Multiplying by the zero that counts can be undone.** -/
theorem zero_undo {p p' : Kept} (h : p * zero = p' * zero) : p = p' := by
  ext1 n
  have := congrArg (coeff · (n + 1)) h
  simpa only [zero, coeff_mul_X] using this

/-- `x` zeros over `y` zeros is whatever `x` over `y` is, though the values say only `0/0`. -/
theorem zeros_over_zeros (r x y : Written) : C r * (C y * zero) = C x * zero ↔ r * y = x := by
  constructor
  · intro h
    rw [← mul_assoc, ← C_mul] at h
    exact C_injective (zero_undo h)
  · rintro rfl
    rw [C_mul, mul_assoc]

/-- Written out, `(x - x) * (y - y)` is `2xy - 2xy`: twice one zero. -/
theorem two_zeros_written (x y : Written) :
    unfold (C x * zero * (C y * zero)) = unfold (C (2 * (x * y)) * zero) := by
  simp only [map_mul, unfold_C, unfold_zero, map_ofNat]
  calc x * (1 + less) * (y * (1 + less)) = x * y * (1 + 2 * less + less * less) := by ring
    _ = _ := by rw [less_less]; ring

/-- **Counted, two zeros stay two.** -/
theorem two_zeros_kept {x y : Written} (h : x * y ≠ 0) :
    C x * zero * (C y * zero) ≠ C (2 * (x * y)) * zero := fun e => h (by
  have e : C (x * y) * X ^ 2 = C (2 * (x * y)) * X ^ 1 := by
    rw [pow_one, C_mul]; simp only [zero] at e; rw [← e]; ring
  have := congrArg (coeff · 2) e
  simpa only [coeff_C_mul_X_pow, if_true, show (2 : ℕ) ≠ 1 by decide, if_false] using this)

/-- **What one zero and two zeros hold is no single term.** -/
theorem needs_a_list {x y : Written} (hx : x ≠ 0) (hy : y ≠ 0) (c : Written) (k : ℕ) :
    C x * zero ^ 1 + C y * zero ^ 2 ≠ C c * zero ^ k := fun e => by
  have h₁ := congrArg (coeff · 1) e
  have h₂ := congrArg (coeff · 2) e
  simp only [zero, coeff_add, coeff_C_mul_X_pow] at h₁ h₂
  by_cases hk : k = 1
  · subst hk; exact hy (by simpa using h₂)
  · exact hx (by simpa [Ne.symm hk] using h₁)

/-! ### Why it is not `1 - 1` -/

variable {S : Type*} [CommSemiring S]

/-- Call them equal, and two zeros are twice one. -/
theorem if_equal (f : Kept →+* S) (h : f zero = f (C (1 + less))) : f zero * f zero = f zero + f zero := by
  rw [h, ← map_mul, ← map_add, ← C_mul, ← C_add]
  congr 2

/-- Give it an inverse as well, and it is `2`. -/
theorem if_inverse (f : Kept →+* S) (h : f zero = f (C (1 + less))) {u : S} (hu : f zero * u = 1) : f zero = 2 := by
  calc f zero = f zero * f zero * u := by rw [mul_assoc, hu, mul_one]
    _ = (f zero + f zero) * u := by rw [if_equal f h]
    _ = 2 := by rw [add_mul, hu]; norm_num

end Distinctions.Erasing
