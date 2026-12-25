import Distinctions.Ledger
import Mathlib.Order.Compare

/-!
# Measuring

A measurement settles how one line stands to another: less, the same, or greater. It is recorded beside the book and changes no line
in it. An answer then has to agree with all that was measured. This is `settle` in `Reals` of `cott-ledger`.

* What was still possible can be measured, and then it is so (`measured_so`, `measured_fits`). What was ruled out cannot
  (`ruled_out`).
* A measurement keeps exactly the possibilities that agree with it (`measured_exact`), and makes none (`measured_narrows`).
* **Everything that rests on the same pair then agrees** (`pair_told`, `six_told`), and what shares no choice with it is not touched
  (`measured_apart`).
* **Measuring is what tells the sides of a pair apart** (`root_told`). The names of lines still carry nothing (`measured_rename`).
-/

namespace Distinctions.Ledger

variable {I K Q : Type*}

/-- A measurement that was made: `left` stands to `right` as `order`. -/
structure Settled (I : Type*) where
  left : I
  order : Ordering
  right : I

/-- The lines some measurements are about. -/
def about (M : Set (Settled I)) : Set I := {i | ∃ m ∈ M, i = m.left ∨ i = m.right}

/-- The values agree with a measurement. -/
def Settled.Agrees [LinearOrder K] (m : Settled I) (v : I → K) : Prop := cmp (v m.left) (v m.right) = m.order

/-- **The answer after measuring**: every way the lines asked about can come out that fits all they rest on, and all the
measurements rest on, and agrees with every measurement. The measurements are a set, so their order carries nothing. -/
def Measured (K : Type*) [CommRing K] [LinearOrder K] (e : Book I) (M : Set (Settled I)) (q : Q → I) : Set (Q → K) :=
  {a | ∃ v : I → K, Fits e {i | Rests e (Set.range q ∪ about M) i} v ∧ (∀ m ∈ M, m.Agrees v) ∧ a = v ∘ q}

variable {e e' : Book I} {M M' : Set (Settled I)} {q : Q → I}

theorem Rests.mono {S T : Set I} (h : S ⊆ T) {i : I} (hi : Rests e S i) : Rests e T i := by
  induction hi with
  | asked m => exact .asked (h m)
  | mentioned _ m ih => exact .mentioned ih m

theorem rests_union {S T : Set I} {i : I} : Rests e (S ∪ T) i ↔ Rests e S i ∨ Rests e T i := by
  constructor
  · intro h
    induction h with
    | asked m => exact m.imp .asked .asked
    | mentioned _ m ih => exact ih.imp (.mentioned · m) (.mentioned · m)
  · rintro (h | h)
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right

theorem about_mono (h : M ⊆ M') : about M ⊆ about M' := fun _ ⟨m, hm, hi⟩ => ⟨m, h hm, hi⟩

theorem about_union : about (M ∪ M') = about M ∪ about M' := by
  ext i
  constructor
  · rintro ⟨m, hm | hm, hi⟩
    · exact .inl ⟨m, hm, hi⟩
    · exact .inr ⟨m, hm, hi⟩
  · rintro (h | h)
    · exact about_mono Set.subset_union_left h
    · exact about_mono Set.subset_union_right h

section
variable [CommRing K] [LinearOrder K]

/-- Before any measurement it is the answer of the book. -/
theorem measured_none : Measured K e ∅ q = Possible K e q := by
  have : about (∅ : Set (Settled I)) = ∅ := by ext; simp [about]
  simp [Measured, Possible, this]

/-- **Measuring only rules things out.** -/
theorem measured_narrows (h : M ⊆ M') : Measured K e M' q ⊆ Measured K e M q := by
  rintro _ ⟨v, hv, hM, rfl⟩
  exact ⟨v, fun i hi => hv i (hi.mono (Set.union_subset_union_right _ (about_mono h))), fun m hm => hM m (h hm), rfl⟩

/-- **It keeps exactly what agrees with it**, in every question that asks about its two lines. -/
theorem measured_exact {m : Settled I} {a b : Q} (ha : q a = m.left) (hb : q b = m.right) :
    Measured K e (insert m M) q = {x ∈ Measured K e M q | cmp (x a) (x b) = m.order} := by
  ext x
  constructor
  · intro hx
    refine ⟨measured_narrows (Set.subset_insert m M) hx, ?_⟩
    obtain ⟨v, _, hM, rfl⟩ := hx
    simpa [Settled.Agrees, ha, hb] using hM m (Set.mem_insert m M)
  · rintro ⟨⟨v, hv, hM, rfl⟩, hx⟩
    refine ⟨v, fun i hi => hv i (hi.mono ?_), ?_, rfl⟩
    · rintro j (hj | ⟨n, rfl | hn, hj⟩)
      · exact .inl hj
      · rcases hj with rfl | rfl
        · exact .inl ⟨a, ha⟩
        · exact .inl ⟨b, hb⟩
      · exact .inr ⟨n, hn, hj⟩
    · rintro n (rfl | hn)
      · simpa [Settled.Agrees, ha, hb] using hx
      · exact hM n hn

/-! ## One question -/

/-- How `x` may still stand to `y`. -/
def Orders (K : Type*) [CommRing K] [LinearOrder K] (e : Book I) (M : Set (Settled I)) (x y : I) : Set Ordering :=
  {o | ∃ a ∈ Measured K e M ![x, y], cmp (a 0) (a 1) = o}

/-- **What was possible can be measured, and then it is so**: it is the one order left. -/
theorem measured_so {x y : I} {o : Ordering} (h : o ∈ Orders K e M x y) : Orders K e (insert ⟨x, o, y⟩ M) x y = {o} := by
  have ex := measured_exact (K := K) (e := e) (M := M) (q := ![x, y]) (m := ⟨x, o, y⟩) (a := 0) (b := 1) rfl rfl
  ext o'
  simp only [Orders, ex, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ⟨_, h1⟩, h2⟩
    exact h2.symm.trans h1
  · rintro rfl
    obtain ⟨a, ha, hc⟩ := h
    exact ⟨a, ⟨ha, hc⟩, hc⟩

/-- **What was ruled out cannot be measured**: nothing would fit any question any more. -/
theorem ruled_out {x y : I} {o : Ordering} (h : o ∉ Orders K e M x y) : Measured K e (insert ⟨x, o, y⟩ M) q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨v, hv, hM, rfl⟩
  refine h ⟨v ∘ ![x, y], ⟨v, fun i hi => hv i (hi.mono ?_), fun m hm => hM m (.inr hm), rfl⟩, hM ⟨x, o, y⟩ (.inl rfl)⟩
  rintro j (⟨k, rfl⟩ | hj)
  · refine .inr ⟨⟨x, o, y⟩, .inl rfl, ?_⟩
    fin_cases k
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr (about_mono (Set.subset_insert _ _) hj)

/-- The measurements made so far can all be met at once. -/
def Sound (K : Type*) [CommRing K] [LinearOrder K] (e : Book I) (M : Set (Settled I)) : Prop :=
  ∃ v : I → K, Fits e {i | Rests e (about M) i} v ∧ ∀ m ∈ M, m.Agrees v

theorem sound_none : Sound K e ∅ := by
  refine ⟨0, fun i hi => ?_, fun _ h => h.elim⟩
  have : ∀ i, ¬ Rests e (about (∅ : Set (Settled I))) i := by
    intro i hi
    induction hi with
    | asked m => obtain ⟨_, h, _⟩ := m; exact h
    | mentioned _ _ ih => exact ih
  exact (this i hi).elim

/-- **So measuring one possible thing after another never runs into a contradiction**, in any number of steps. -/
theorem measured_fits {x y : I} {o : Ordering} (h : o ∈ Orders K e M x y) : Sound K e (insert ⟨x, o, y⟩ M) := by
  obtain ⟨_, ⟨v, hv, hM, rfl⟩, hc⟩ := h
  refine ⟨v, fun i hi => hv i (hi.mono ?_), ?_⟩
  · rintro j ⟨m, rfl | hm, hj⟩
    · rcases hj with rfl | rfl
      · exact .inl ⟨0, rfl⟩
      · exact .inl ⟨1, rfl⟩
    · exact .inr ⟨m, hm, hj⟩
  · rintro m (rfl | hm)
    · exact hc
    · exact hM m hm

/-! ## What a measurement does not touch -/

/-- **What shares no choice with a measurement is not touched by it.** The two may share lines, as long as those have one value
whatever is chosen. -/
theorem measured_apart (sound : Sound K e M')
    (fixed : ∀ i, Rests e (Set.range q ∪ about M) i → Rests e (about M') i → ∀ v w : I → K,
      Fits e {i | Rests e (Set.range q ∪ about M) i} v → Fits e {i | Rests e (about M') i} w → v i = w i) :
    Measured K e (M ∪ M') q = Measured K e M q := by
  classical
  refine (measured_narrows Set.subset_union_left).antisymm ?_
  rintro _ ⟨v, hv, hM, rfl⟩
  obtain ⟨w, hw, hM'⟩ := sound
  let u : I → K := fun i => if Rests e (Set.range q ∪ about M) i then v i else w i
  have uv : ∀ i, Rests e (Set.range q ∪ about M) i → u i = v i := fun i hi => if_pos hi
  have uw : ∀ i, Rests e (about M') i → u i = w i := by
    intro i hi
    by_cases h : Rests e (Set.range q ∪ about M) i
    · rw [uv i h]; exact fixed i h hi v w hv hw
    · exact if_neg h
  refine ⟨u, fun i hi => ?_, ?_, ?_⟩
  · have hi' : Rests e (Set.range q ∪ about M) i ∨ Rests e (about M') i := by
      rw [← rests_union, Set.union_assoc, ← about_union]; exact hi
    rcases hi' with h | h
    · rw [uv i h]; exact (Entry.holds_congr (fun j hj => uv j (.mentioned h hj)) _).2 (hv i h)
    · rw [uw i h]; exact (Entry.holds_congr (fun j hj => uw j (.mentioned h hj)) _).2 (hw i h)
  · rintro m (hm | hm)
    · have := hM m hm
      rwa [Settled.Agrees, uv _ (.asked (.inr ⟨m, hm, .inl rfl⟩)), uv _ (.asked (.inr ⟨m, hm, .inr rfl⟩))]
    · have := hM' m hm
      rwa [Settled.Agrees, uw _ (.asked ⟨m, hm, .inl rfl⟩), uw _ (.asked ⟨m, hm, .inr rfl⟩)]
  · funext k
    exact (uv _ (.asked (.inl ⟨k, rfl⟩))).symm

/-- In particular where all that is shared is whole numbers. -/
theorem measured_apart_whole (sound : Sound K e M')
    (shared : ∀ i, Rests e (Set.range q ∪ about M) i → Rests e (about M') i → ∃ n, e i = .whole n) :
    Measured K e (M ∪ M') q = Measured K e M q := by
  refine measured_apart sound fun i h h' v w hv hw => ?_
  obtain ⟨n, hn⟩ := shared i h h'
  have h1 := hv i h
  have h2 := hw i h'
  rw [hn] at h1 h2
  exact h1.trans h2.symm

/-! ## Names still carry nothing -/

/-- The same measurement with its lines renamed. -/
def Settled.map (σ : I → I) (m : Settled I) : Settled I := ⟨σ m.left, m.order, σ m.right⟩

theorem about_map (σ : I → I) : about (Settled.map σ '' M) = σ '' about M := by
  ext i
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl | rfl⟩
    · exact ⟨_, ⟨m, hm, .inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨m, hm, .inr rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m, hm, rfl | rfl⟩, rfl⟩
    · exact ⟨_, ⟨m, hm, rfl⟩, .inl rfl⟩
    · exact ⟨_, ⟨m, hm, rfl⟩, .inr rfl⟩

theorem measured_rename_subset (e : Book I) (M : Set (Settled I)) (σ : Equiv.Perm I) (q : Q → I) :
    Measured K (e.rename σ) (Settled.map σ '' M) (σ ∘ q) ⊆ Measured K e M q := by
  rintro _ ⟨v, hv, hM, rfl⟩
  refine ⟨v ∘ σ, fun i hi => ?_, fun m hm => hM _ ⟨m, hm, rfl⟩, rfl⟩
  have := hv (σ i) (by have := rests_rename e σ hi; rwa [Set.image_union, ← Set.range_comp, ← about_map] at this)
  rwa [Book.rename, Equiv.symm_apply_apply, Entry.holds_map] at this

/-- **A measurement is between lines, and not about which line is which.** Rename the lines in the book and in what was measured,
and no answer changes. Exchanging the sides of a pair is such a renaming (`swap_eq_rename`). -/
theorem measured_rename (e : Book I) (M : Set (Settled I)) (σ : Equiv.Perm I) (q : Q → I) :
    Measured K (e.rename σ) (Settled.map σ '' M) (σ ∘ q) = Measured K e M q := by
  refine (measured_rename_subset e M σ q).antisymm ?_
  have := measured_rename_subset (K := K) (e.rename σ) (Settled.map σ '' M) σ.symm (σ ∘ q)
  have hm : Settled.map σ.symm '' (Settled.map σ '' M) = M := by
    rw [← Set.image_comp]
    convert Set.image_id M
    simp [Settled.map]
  rwa [rename_back, hm, ← Function.comp_assoc, show (σ.symm ∘ σ : I → I) = id from funext σ.symm_apply_apply,
    Function.id_comp] at this

end

/-! ## A pair -/

section Pair
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **One measurement tells a pair.** The two sides are fixed up to which is which, so once one is known to be the greater, both have
one value each, and so has all that is worked out from them. -/
theorem pair_told {s p a b : I} {v w : I → K} (hv : (Entry.opened s p b).Holds v (v a)) (hw : (Entry.opened s p b).Holds w (w a))
    (hs : v s = w s) (hp : v p = w p) (gv : v b < v a) (gw : w b < w a) : v a = w a ∧ v b = w b := by
  obtain ⟨v1, v2⟩ := hv
  obtain ⟨w1, w2⟩ := hw
  have h : (v a - w a) * (v a - w b) = 0 := by linear_combination v a * (v1 - w1 + hs) - v2 + w2 - hp
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨by linarith, by linarith⟩
  · exfalso; linarith

end Pair

/-- `{a, b}` closing to `0` and `-2`: the two square roots of `2`. -/
def root : Book (Fin 4) := ![.whole 0, .whole (-2), .opened 0 1 3, .opened 0 1 2]

theorem root_fits {t : ℝ} (ht : t * t = 2) : Fits root Set.univ ![0, -2, t, -t] := by
  intro i _
  fin_cases i <;> simp [root, Entry.Holds, ht]

/-- **Measuring is what tells the sides apart.** Before, either side may be the positive one, and the answer for one is the answer
for the other. Once one is measured to be greater than `0`, it is `√2` and the other is `-√2`. -/
theorem root_told : Measured ℝ root ∅ ![2] = Measured ℝ root ∅ ![3] ∧
    Orders ℝ root ∅ 2 0 = {.lt, .gt} ∧ Measured ℝ root {⟨2, .gt, 0⟩} ![2, 3] = {![√2, -√2]} := by
  have sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have pos : (0 : ℝ) < √2 := by positivity
  have read : ∀ {S : Set (Fin 4)} {v : Fin 4 → ℝ}, (2 : Fin 4) ∈ S → Fits root {i | Rests root S i} v →
      v 0 = 0 ∧ v 3 = -v 2 ∧ (v 2 = √2 ∨ v 2 = -√2) := by
    intro S v h2 hv
    have r2 : Rests root S 2 := .asked h2
    have h0 : v 0 = ((0 : ℤ) : ℝ) := hv 0 (.mentioned r2 (.inl rfl))
    have h1 : v 1 = ((-2 : ℤ) : ℝ) := hv 1 (.mentioned r2 (.inr (.inl rfl)))
    obtain ⟨a, b⟩ : v 2 + v 3 = v 0 ∧ v 2 * v 3 = v 1 := hv 2 r2
    push_cast at h0 h1
    have h3 : v 3 = -v 2 := by linarith
    refine ⟨h0, h3, ?_⟩
    rw [h3, h1] at b
    exact mul_self_eq_mul_self_iff.1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [measured_none, measured_none]
    have h := either_side (K := ℝ) (e := root) (a := 2) (b := 3) (s := 0) (p := 1) ⟨rfl, rfl, by decide, by decide⟩
      (fun i h2 h3 => by fin_cases i <;> simp_all [root, Entry.mentions]) ![3]
    rw [← h]
    congr 1
    funext k; fin_cases k; rfl
  · ext o
    simp only [Orders, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, _, rfl⟩, rfl⟩
      obtain ⟨h0, _, h | h⟩ := read (.inl ⟨0, rfl⟩) hv
      · right; change cmp (v 2) (v 0) = _; rw [h, h0, cmp_eq_gt_iff]; exact pos
      · left; change cmp (v 2) (v 0) = _; rw [h, h0, cmp_eq_lt_iff]; linarith
    · rintro (rfl | rfl)
      · refine ⟨_, ⟨![0, -2, -√2, - -√2], fun i _ => root_fits (by linarith) i trivial, fun _ h => h.elim, rfl⟩, ?_⟩
        change cmp (-√2) 0 = _
        rw [cmp_eq_lt_iff]; linarith
      · refine ⟨_, ⟨![0, -2, √2, -√2], fun i _ => root_fits sq i trivial, fun _ h => h.elim, rfl⟩, ?_⟩
        change cmp (√2) 0 = _
        rw [cmp_eq_gt_iff]; exact pos
  · ext a
    constructor
    · rintro ⟨v, hv, hM, rfl⟩
      obtain ⟨h0, h3, h⟩ := read (.inl ⟨0, rfl⟩) hv
      have g : cmp (v 2) (v 0) = .gt := hM _ rfl
      rw [cmp_eq_gt_iff, h0] at g
      have h2 : v 2 = √2 := h.resolve_right fun h => by linarith
      funext k
      fin_cases k
      · exact h2
      · change v 3 = -√2; rw [h3, h2]
    · rintro rfl
      refine ⟨![0, -2, √2, -√2], fun i _ => root_fits sq i trivial, ?_, by funext k; fin_cases k <;> rfl⟩
      rintro _ rfl
      change cmp (√2) 0 = _
      rw [cmp_eq_gt_iff]; exact pos

/-! ## Two ways to the root of six -/

/-- Three pairs, for the roots of `2`, `3` and `6`, and on the last line a root of `2` times a root of `3`. -/
def six : Book (Fin 11) := ![.whole 0, .whole (-2), .whole (-3), .whole (-6), .opened 0 1 5, .opened 0 1 4, .opened 0 2 7,
  .opened 0 2 6, .opened 0 3 9, .opened 0 3 8, .closed .polarize 4 6]

theorem six_fits {a b c : ℝ} (ha : a * a = 2) (hb : b * b = 3) (hc : c * c = 6) :
    Fits six Set.univ ![0, -2, -3, -6, a, -a, b, -b, c, -c, a * b] := by
  intro i _
  fin_cases i <;> simp [six, Entry.Holds, ha, hb, hc]

/-- **Settling one now settles the other.** Before, a root of `2` times a root of `3` is the separate root of `6` or its opposite.
Measure that they are the same, and either sign is still possible. Measure the sign of the product, and the root of `6` has that sign too,
though nobody measured it. -/
theorem six_told :
    (∀ v : Fin 11 → ℝ, Fits six Set.univ v → v 10 = v 8 ∨ v 10 = -v 8) ∧
    Orders ℝ six {⟨10, .eq, 8⟩} 8 0 = {.lt, .gt} ∧
    Orders ℝ six {⟨10, .lt, 0⟩, ⟨10, .eq, 8⟩} 8 0 = {.lt} := by
  have s2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0 : ℝ) < √2 := by positivity
  have p3 : (0 : ℝ) < √3 := by positivity
  have pp : 0 < √2 * √3 := mul_pos p2 p3
  have s6 : (√2 * √3) * (√2 * √3) = (6 : ℝ) := by linear_combination (√3 * √3) * s2 + 2 * s3
  have fitP := six_fits s2 s3 s6
  have fitN := six_fits (a := -√2) (b := √3) (c := -√2 * √3) (by linarith) s3 (by linarith)
  have ne : ∀ {M : Set (Settled (Fin 11))} {o : Ordering}, o ∈ Orders ℝ six M 8 0 → o ≠ .eq := by
    rintro M _ ⟨_, ⟨v, hv, _, rfl⟩, rfl⟩ h
    have r8 : Rests six (Set.range ![8, 0] ∪ about M) 8 := .asked (.inl ⟨0, rfl⟩)
    have h0 : v 0 = ((0 : ℤ) : ℝ) := hv 0 (.mentioned r8 (.inl rfl))
    have h3 : v 3 = ((-6 : ℤ) : ℝ) := hv 3 (.mentioned r8 (.inr (.inl rfl)))
    obtain ⟨_, b⟩ : v 8 + v 9 = v 0 ∧ v 8 * v 9 = v 3 := hv 8 r8
    have h8 : v 8 = v 0 := cmp_eq_eq_iff _ _ |>.1 h
    rw [h8, h0, h3] at b
    norm_num at b
  have low : ∀ {M : Set (Settled (Fin 11))}, (∀ m ∈ M, m.Agrees ![0, -2, -3, -6, -√2, - -√2, √3, -√3, -√2 * √3, -(-√2 * √3), -√2 * √3]) →
      Ordering.lt ∈ Orders ℝ six M 8 0 := by
    intro M hM
    refine ⟨_, ⟨_, fun i _ => fitN i trivial, hM, rfl⟩, ?_⟩
    change cmp (-√2 * √3) 0 = _
    rw [cmp_eq_lt_iff]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have h0 : v 0 = ((0 : ℤ) : ℝ) := hv 0 trivial
    have h1 : v 1 = ((-2 : ℤ) : ℝ) := hv 1 trivial
    have h2 : v 2 = ((-3 : ℤ) : ℝ) := hv 2 trivial
    have h3 : v 3 = ((-6 : ℤ) : ℝ) := hv 3 trivial
    push_cast at h0 h1 h2 h3
    have h10 : v 10 = v 4 * v 6 := hv 10 trivial
    rw [h10]
    exact same_or_opposite (K := ℝ) (z := 0) (a := 1) (b := 2) (c := 3) (r := 4) (r' := 5) (t := 6) (t' := 7) (u := 8) (u' := 9)
      (hv 4 trivial) (hv 6 trivial) (hv 8 trivial) h0 (by rw [h1, h2, h3]; norm_num)
  · ext o
    constructor
    · intro h
      cases o
      · exact .inl rfl
      · exact absurd rfl (ne h)
      · exact .inr rfl
    · rintro (rfl | rfl)
      · refine low ?_
        rintro _ rfl
        exact (cmp_eq_eq_iff _ _).2 rfl
      · refine ⟨_, ⟨_, fun i _ => fitP i trivial, ?_, rfl⟩, ?_⟩
        · rintro _ rfl
          exact (cmp_eq_eq_iff _ _).2 rfl
        · change cmp (√2 * √3) 0 = _
          rw [cmp_eq_gt_iff]; exact pp
  · ext o
    constructor
    · rintro ⟨_, ⟨v, _, hM, rfl⟩, rfl⟩
      have g1 : cmp (v 10) (v 0) = .lt := hM ⟨10, .lt, 0⟩ (.inl rfl)
      have g2 : cmp (v 10) (v 8) = .eq := hM ⟨10, .eq, 8⟩ (.inr rfl)
      rw [cmp_eq_eq_iff] at g2
      rw [g2] at g1
      exact g1
    · rintro rfl
      refine low ?_
      rintro _ (rfl | rfl)
      · change cmp (-√2 * √3) 0 = _
        rw [cmp_eq_lt_iff]; linarith
      · exact (cmp_eq_eq_iff _ _).2 rfl

/-- So the opposite sign can no longer be measured. -/
theorem six_refuses : Measured ℝ six {⟨8, .gt, 0⟩, ⟨10, .lt, 0⟩, ⟨10, .eq, 8⟩} ![8] = ∅ :=
  ruled_out (by rw [six_told.2.2]; decide)

end Distinctions.Ledger
