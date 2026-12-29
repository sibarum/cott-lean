import Distinctions.Chains

/-!
# What a loop reaches and a tree does not

Two triangles, one of `+` and one of `×`, and only `0` and `1` to put in.

* **A tree stays where it starts** (`tree_stays`, `tree_never`). Take a graph without loops whose ports hold values from `F`, and look for its answers in any larger field `K`. If it
  says anything, it settles one value, and that value is in `F`. So `+`, `×` and undoing both never leave the numbers put in, however large the tree.
* **One loop leaves** (`Loop`). Let the two triangles share two ports: `x + y = s` and `x × y = p`. Then `x` is a zero of `x² − s x + p` (`loop_iff`):
  * `s = 0`, `p = 1`: `i` or `−i` (`loop_i`), and no fraction (`loop_i_rat`);
  * `s = 4`, `p = 2`: `2 + √2` or `2 − √2` (`loop_root`), and no fraction (`loop_root_rat`);
  * `s = 1`, `p = 1`: a sixth of a turn (`loop_sixth`);
  * `s = 5`, `p = 6`: `2` or `3` (`loop_five_six`). A loop need not leave.
* Both halves together: `loop_not_tree`.

Known: a loop is an equation, and solutions of equations can lie outside the field. What a finite graph reaches this way is algebraic, so not `π`; that is not proved here.
-/

namespace Distinctions.Reach

open Distinctions.Joining Distinctions.Chains

/-! ## Trees -/

section
variable {F K : Type} [Field F] [Field K] (f : F →+* K)

/-- The same tree, read in a larger field. -/
def cast : {ι : Type} → Tree F ι → Tree K ι
  | _, .plus => .plus
  | _, .times => .times
  | _, .holds w h => .holds (fun i => f (w i)) fun e => h (funext fun i => f.injective (by simpa using congrFun e i))
  | _, .join A B => .join (cast A) (cast B)
  | _, .name e A => .name e (cast A)

theorem at_map {ι : Type} (y : Fin 2 → F) (x : ι → Fin 2 → F) : (at_ (fun i => f (y i)) fun o i => f (x o i)) = fun o i => f (at_ y x o i) := by
  funext o i; cases o <;> rfl

/-- The table of the larger reading has its numbers in the smaller field. -/
theorem table_cast {ι : Type} (t : Tree F ι) : ∃ T : MultilinearMap K (fun _ : ι => Fin 2 → K) K, (∀ x, (cast f t).fits x ↔ T x = 0) ∧
    ∀ x : ι → Fin 2 → F, ∃ a, T (fun o i => f (x o i)) = f a := by
  induction t with
  | plus =>
    refine ⟨entry (fun o => o.elim 0 fun _ => 1) + entry (fun o => o.elim 1 fun p => p.elim 0 fun _ => 1) - entry (fun o => o.elim 1 fun p => p.elim 1 fun _ => 0),
      fun x => ?_, fun x => ⟨x none 0 * (x (some none) 1 * x (some (some ())) 1) + x none 1 * (x (some none) 0 * x (some (some ())) 1) -
        x none 1 * (x (some none) 1 * x (some (some ())) 0), ?_⟩⟩
    · simp [cast, Tree.fits, entry_apply, Fintype.prod_option, mul_assoc]
    · simp [entry_apply, Fintype.prod_option]
  | times =>
    refine ⟨entry (fun o => o.elim 0 fun p => p.elim 0 fun _ => 1) - entry (fun o => o.elim 1 fun p => p.elim 1 fun _ => 0), fun x => ?_,
      fun x => ⟨x none 0 * (x (some none) 0 * x (some (some ())) 1) - x none 1 * (x (some none) 1 * x (some (some ())) 0), ?_⟩⟩
    · simp [cast, Tree.fits, entry_apply, Fintype.prod_option, mul_assoc]
    · simp [entry_apply, Fintype.prod_option]
  | holds w h =>
    refine ⟨f (w 0) • entry (fun _ => 1) - f (w 1) • entry (fun _ => 0), fun x => ?_, fun x => ⟨w 0 * x () 1 - w 1 * x () 0, ?_⟩⟩
    · simp [cast, Tree.fits, entry_apply]
    · simp [entry_apply]
  | join A B hA hB =>
    obtain ⟨S, hS, eS⟩ := hA
    obtain ⟨T, hT, eT⟩ := hB
    refine ⟨mult (fixed S ![1, 0]) (fixed T ![0, 1]) - mult (fixed S ![0, 1]) (fixed T ![1, 0]), fun x => ?_, fun x => ?_⟩
    · have := fits_pair ![S (at_ ![1, 0] (x ∘ Sum.inl)), S (at_ ![0, 1] (x ∘ Sum.inl))] ![T (at_ ![1, 0] (x ∘ Sum.inr)), T (at_ ![0, 1] (x ∘ Sum.inr))]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [_root_.sub_apply, mult_apply, mult_apply, fixed_apply, fixed_apply, fixed_apply, fixed_apply, ← this]
      simp only [cast, Tree.fits, hS, hT]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      rw [split S y, split T y, mul_comm (y 0) (S _), mul_comm (y 1) (S _)]
    · have one : (![1, 0] : Fin 2 → K) = fun i => f ((![1, 0] : Fin 2 → F) i) := by ext i; fin_cases i <;> simp
      have two : (![0, 1] : Fin 2 → K) = fun i => f ((![0, 1] : Fin 2 → F) i) := by ext i; fin_cases i <;> simp
      obtain ⟨a, ha⟩ := eS (at_ ![1, 0] (x ∘ Sum.inl))
      obtain ⟨b, hb⟩ := eT (at_ ![0, 1] (x ∘ Sum.inr))
      obtain ⟨c, hc⟩ := eS (at_ ![0, 1] (x ∘ Sum.inl))
      obtain ⟨d, hd⟩ := eT (at_ ![1, 0] (x ∘ Sum.inr))
      rw [← at_map, ← one] at ha hd
      rw [← at_map, ← two] at hb hc
      refine ⟨a * b - c * d, ?_⟩
      rw [_root_.sub_apply, mult_apply, mult_apply, fixed_apply, fixed_apply, fixed_apply, fixed_apply, map_sub, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
      rfl
  | name e A hA =>
    obtain ⟨S, hS, eS⟩ := hA
    exact ⟨S.domDomCongr e, fun x => by simp only [cast, Tree.fits, hS]; rfl, fun x => eS (x ∘ e)⟩

/-- **A tree stays where it starts.** Whatever larger field its answers are looked for in, if it says anything it settles one value, and that is one of the smaller field. -/
theorem tree_stays (t : Tree F Unit) (h : ∃ v, ¬ (cast f t).says v) :
    ∃ w : Fin 2 → F, w ≠ 0 ∧ ∀ v, (cast f t).says v ↔ Same (fun i => f (w i)) v := by
  obtain ⟨T, hT, eT⟩ := table_cast f t
  obtain ⟨a, ha⟩ := eT fun _ => ![1, 0]
  obtain ⟨b, hb⟩ := eT fun _ => ![0, 1]
  have up : ∀ c : Fin 2 → K, Function.update (fun _ : Unit => (0 : Fin 2 → K)) () c = fun _ => c := fun c => by funext o; simp
  have lin : ∀ v : Fin 2 → K, T (fun _ => v) = v 0 * f a + v 1 * f b := fun v => by
    have e : v = v 0 • (fun i => f ((![1, 0] : Fin 2 → F) i)) + v 1 • (fun i => f ((![0, 1] : Fin 2 → F) i)) := by ext i; fin_cases i <;> simp
    have s := T.map_update_add (fun _ => 0) () (v 0 • fun i => f ((![1, 0] : Fin 2 → F) i)) (v 1 • fun i => f ((![0, 1] : Fin 2 → F) i))
    rw [T.map_update_smul, T.map_update_smul, up, up, up, ← e, ha, hb] at s
    simpa using s
  have tells : ∀ v, (cast f t).says v ↔ v 0 * f a + v 1 * f b = 0 := fun v => by rw [Tree.says, hT, lin]
  refine ⟨![b, -a], fun e => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ := h
    have b0 : b = 0 := by simpa using congrFun e 0
    have a0 : a = 0 := by simpa using congrFun e 1
    exact hv ((tells v).2 (by simp [a0, b0]))
  · rw [tells, Same]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    constructor <;> intro e <;> linear_combination e

/-- So a tree that fits a number from outside fits everything: it cannot single it out. -/
theorem tree_never {x : K} (hx : ∀ a, f a ≠ x) (t : Tree F Unit) (h : (cast f t).says ![x, 1]) (v : Fin 2 → K) : (cast f t).says v := by
  by_contra hv
  obtain ⟨w, w0, hw⟩ := tree_stays f t ⟨v, hv⟩
  have e := (hw _).1 h
  simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at e
  by_cases h1 : w 1 = 0
  · refine w0 (funext fun i => ?_)
    have h0 : w 0 = 0 := f.injective (by rw [map_zero]; simpa [h1] using e)
    fin_cases i <;> simp [h0, h1]
  · have f1 : f (w 1) ≠ 0 := fun z => h1 (f.injective (by rw [z, map_zero]))
    exact hx (w 0 / w 1) (by rw [map_div₀, div_eq_iff f1]; linear_combination e)
end

/-! ## One loop of two triangles -/

section
variable {K : Type} [Field K]

/-- `+` and `×` with both small ports in common. `s` is in the big port of `+`, `p` in that of `×`. -/
def Loop (s p x y : K) : Prop :=
  (Tree.plus : Tree K Three).fits (at_ ![x, 1] (at_ ![y, 1] fun _ => ![s, 1])) ∧ (Tree.times : Tree K Three).fits (at_ ![x, 1] (at_ ![y, 1] fun _ => ![p, 1]))

theorem loop_plain (s p x y : K) : Loop s p x y ↔ x + y = s ∧ x * y = p := and_congr (plus_plain x y s) (times_plain x y p)

/-- What fits is a zero of `x² − s x + p`. -/
theorem loop_iff (s p x : K) : (∃ y, Loop s p x y) ↔ x ^ 2 - s * x + p = 0 := by
  simp only [loop_plain]
  constructor
  · rintro ⟨y, h, h'⟩; linear_combination x * h - h'
  · intro h; exact ⟨s - x, by ring, by linear_combination -h⟩

/-- A sixth of a turn: three steps are half a turn. -/
theorem loop_sixth {x : K} (h : ∃ y, Loop 1 1 x y) : x ^ 3 = -1 := by
  linear_combination (x + 1) * (loop_iff 1 1 x).1 h
end

/-- **From `0` and `1`, two triangles and one loop: `i`.** -/
theorem loop_i (x : ℂ) : (∃ y, Loop 0 1 x y) ↔ x = Complex.I ∨ x = -Complex.I := by
  rw [loop_iff, show x ^ 2 - 0 * x + 1 = (x - Complex.I) * (x + Complex.I) by linear_combination Complex.I_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem loop_i_rat (x : ℚ) : ¬ ∃ y, Loop 0 1 x y := by
  rw [loop_iff]; nlinarith [sq_nonneg x]

theorem loop_root (x : ℝ) : (∃ y, Loop 4 2 x y) ↔ x = 2 + √2 ∨ x = 2 - √2 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [loop_iff, show x ^ 2 - 4 * x + 2 = (x - (2 + √2)) * (x - (2 - √2)) by linear_combination h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem loop_root_rat (x : ℚ) : ¬ ∃ y, Loop 4 2 x y := by
  rw [loop_iff]
  intro h
  have r : ((x : ℝ) - 2) ^ 2 = 2 := by exact_mod_cast (by linear_combination h : (x - 2) ^ 2 = 2)
  refine irrational_sqrt_two ⟨|x - 2|, ?_⟩
  rw [← r, Real.sqrt_sq_eq_abs]; push_cast; rfl

theorem loop_five_six (x : ℚ) : (∃ y, Loop 5 6 x y) ↔ x = 2 ∨ x = 3 := by
  rw [loop_iff, show x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Both halves.** One loop over `0` and `1` says `i` or `−i` and nothing else. A tree over all the fractions that fits `i` fits everything. -/
theorem loop_not_tree : (∀ x : ℂ, (∃ y, Loop 0 1 x y) ↔ x = Complex.I ∨ x = -Complex.I) ∧
    ∀ t : Tree ℚ Unit, (cast (algebraMap ℚ ℂ) t).says ![Complex.I, 1] → ∀ v, (cast (algebraMap ℚ ℂ) t).says v :=
  ⟨loop_i, tree_never _ fun a e => by simpa using congrArg Complex.im e⟩

end Distinctions.Reach
