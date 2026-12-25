import Distinctions.Ledger
import Distinctions.Openings
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Opening never contradicts anything

`plain_fits` in `Ledger.lean` leaves three ways for a book to go wrong: division, opening, and unknowns. If new numbers are allowed,
opening is not one of them.

* **A new pair can be opened in any book that fits, and disturbs nothing** (`opened_fits`). Every line keeps its value, no two that differed
  become the same, and the two new sides are none of the old values.
* **The new pair says no more than its two closings** (`says_no_more`): what holds of it holds of every pair that closes the same way.
* **Any number can be opened, each resting on others** (`all_fits`). In numbers where every pair has sides, such as the complex ones, a
  book of whole numbers, closings, subtraction, opened pairs and definitions that do not go round always fits.
* **What is left cannot be repaired by any numbers** (`never_repaired`): `1/0`, and `x = x + 1`.
* When a pair is new and when it was there already is one question (`sides_iff`).
-/

namespace Distinctions.Ledger

variable {I K : Type*}

/-! ## One new pair -/

/-- A fit is a fit in any larger numbers. -/
theorem Entry.holds_hom [CommRing K] {L : Type*} [CommRing L] (f : K →+* L) {E : Entry I} {v : I → K} {x : K} (h : E.Holds v x) :
    E.Holds (f ∘ v) (f x) := by
  rcases E with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d
  · trivial
  · have h : x = n := h
    change f x = n
    rw [h, map_intCast]
  · exact (congrArg f h).trans (map_add f _ _)
  · exact (congrArg f h).trans (map_mul f _ _)
  · exact (map_add f _ _).symm.trans (congrArg f h)
  · exact (map_mul f _ _).symm.trans (congrArg f h)
  · exact (congrArg f h).trans (map_mul f _ _)
  · obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact ⟨k, .inl ⟨by rw [Function.comp_apply, h1, map_natCast], by rw [h2, map_pow]; rfl⟩⟩
    · exact ⟨k, .inr ⟨by rw [Function.comp_apply, h1, map_neg, map_natCast],
        by rw [Function.comp_apply, ← map_pow, ← map_mul, h2, map_one]⟩⟩
  · exact ⟨(map_add f _ _).symm.trans (congrArg f h.1), (map_mul f _ _).symm.trans (congrArg f h.2)⟩
  · exact congrArg f h

variable [DecidableEq I]

/-- The book with a pair opened on two lines. -/
def Book.open (e : Book I) (x y s p : I) : Book I := fun i => if i = x then .opened s p y else if i = y then .opened s p x else e i

/-- **Opening a pair disturbs nothing.** Take any book that fits, over any numbers, and two lines that nothing mentions. Open a pair on them, with
any two other lines for its closings. In the numbers with one new pair the book still fits. Every other line has the value it had, lines that
differed still differ, and neither side is a value there was. -/
theorem opened_fits [CommRing K] [Nontrivial K] {e : Book I} {v : I → K} (hv : Fits e Set.univ v) {x y s p : I} (hxy : x ≠ y)
    (hs : s ≠ x ∧ s ≠ y) (hp : p ≠ x ∧ p ≠ y) (free : ∀ i, x ∉ (e i).mentions ∧ y ∉ (e i).mentions) :
    ∃ w : I → Opening K (v s) (v p), Fits (e.open x y s p) Set.univ w ∧
      (∀ i, i ≠ x → i ≠ y → w i = algebraMap K _ (v i)) ∧
      (∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → (w i = w j ↔ v i = v j)) ∧
      ∀ k : K, w x ≠ algebraMap K _ k ∧ w y ≠ algebraMap K _ k := by
  let w : I → Opening K (v s) (v p) := fun i => if i = x then .here _ _ else if i = y then .there _ _ else algebraMap K _ (v i)
  have wx : w x = .here _ _ := if_pos rfl
  have wy : w y = .there _ _ := by simp [w, hxy.symm]
  have old : ∀ i, i ≠ x → i ≠ y → w i = algebraMap K _ (v i) := fun i h h' => by simp only [w]; rw [if_neg h, if_neg h']
  refine ⟨w, fun i _ => ?_, old, fun i j h1 h2 h3 h4 => ?_, fun k => ⟨?_, ?_⟩⟩
  · unfold Book.open
    by_cases h1 : i = x
    · subst h1
      rw [if_pos rfl, wx]
      constructor
      · rw [wy, old s hs.1 hs.2]; exact Opening.closes_add _ _
      · rw [wy, old p hp.1 hp.2]; exact Opening.closes_mul _ _
    · by_cases h2 : i = y
      · subst h2
        rw [if_neg h1, if_pos rfl, wy]
        constructor
        · rw [wx, old s hs.1 hs.2, add_comm]; exact Opening.closes_add _ _
        · rw [wx, old p hp.1 hp.2, mul_comm]; exact Opening.closes_mul _ _
      · rw [if_neg h1, if_neg h2, old i h1 h2]
        refine (Entry.holds_congr (fun j hj => ?_) _).2 (Entry.holds_hom (algebraMap K _) (hv i trivial))
        exact old j (fun h => (free i).1 (h ▸ hj)) (fun h => (free i).2 (h ▸ hj))
  · rw [old i h1 h2, old j h3 h4]; exact QuadraticAlgebra.algebraMap_inj
  · rw [wx]; intro h
    have := congrArg QuadraticAlgebra.im h
    simp [Opening.here] at this
  · rw [wy]; intro h
    have := congrArg QuadraticAlgebra.im h
    simp [Opening.there] at this

/-- **A new pair says no more than its two closings.** Wherever two values close to the same, the new pair maps to them, and so does all that
is worked out from it. So whatever is the same for the new pair is the same for every such pair. -/
theorem says_no_more [CommRing K] {L : Type*} [CommRing L] [Algebra K L] {s p : K} {x y : L} (hs : x + y = algebraMap K L s)
    (hp : x * y = algebraMap K L p) : ∃ f : Opening K s p →ₐ[K] L, f (.here s p) = x ∧ f (.there s p) = y := by
  have hx : x * x = (-p) • 1 + s • x := by
    rw [neg_smul, Algebra.smul_def, Algebra.smul_def, ← hs, ← hp]; ring
  refine ⟨QuadraticAlgebra.lift ⟨x, hx⟩, ?_, ?_⟩
  · simp [QuadraticAlgebra.lift, Opening.here]
  · change s • (1 : L) + (-1 : K) • x = y
    rw [Algebra.smul_def, mul_one, neg_one_smul, ← hs]; ring

omit [DecidableEq I] in
/-- **A pair was there already exactly when `s² - 4p` is a square.** Otherwise it is forced to be new. So sum `0` and product `1` is new to
any numbers that have an order, and `{0, 1}` or `{1, -1}` is not. -/
theorem sides_iff [Field K] (h2 : (2 : K) ≠ 0) (s p : K) : (∃ x y : K, x + y = s ∧ x * y = p) ↔ IsSquare (s ^ 2 - 4 * p) := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨x - y, by ring⟩
  · rintro ⟨g, hg⟩
    refine ⟨(s + g) / 2, (s - g) / 2, by field_simp; ring, ?_⟩
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have e : (s + g) / 2 * ((s - g) / 2) = (s ^ 2 - g * g) / 4 := by
      rw [div_mul_div_comm, show (2 : K) * 2 = 4 by norm_num]; congr 1; ring
    rw [e, ← hg, sub_sub_cancel, mul_div_cancel_left₀ _ h4]

/-! ## Any number of them -/

/-- A line that can always be filled in: anything but division and powers, resting on earlier lines. The two sides of a pair mention each
other, and rest on what comes before both. -/
def Fillable (e : Book ℕ) (i : ℕ) : Prop :=
  match e i with
  | .completed .polarize _ _ => False
  | .acted .polarize _ _ => False
  | .opened s p o => s < i ∧ p < i ∧ s < o ∧ p < o ∧ o ≠ i ∧ e o = .opened s p i
  | E => ∀ j ∈ E.mentions, j < i

/-- What to write on a line, given the earlier ones. The later side of a pair is what the first leaves. -/
def fill [CommRing K] (side : K → K → K) (e : Book ℕ) (i : ℕ) (v : ℕ → K) : K :=
  match e i with
  | .blank => 0
  | .whole n => n
  | .closed .split l r => v l + v r
  | .closed .polarize l r => v l * v r
  | .completed .split t s => v t - v s
  | .completed .polarize _ _ => 0
  | .acted .split n y => v n * v y
  | .acted .polarize _ _ => 0
  | .opened s p o => if o < i then v s - v o else side (v s) (v p)
  | .defined d => v d

theorem fill_congr [CommRing K] (side : K → K → K) {e : Book ℕ} {i : ℕ} (hi : Fillable e i) {v w : ℕ → K}
    (h : ∀ j < i, v j = w j) : fill side e i v = fill side e i w := by
  unfold Fillable at hi
  unfold fill
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at hi <;>
    try simp only [Entry.mentions, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hi ⊢
  · rw [h _ hi.1, h _ hi.2]
  · rw [h _ hi.1, h _ hi.2]
  · rw [h _ hi.1, h _ hi.2]
  · rw [h _ hi.1, h _ hi.2]
  · split_ifs with ho
    · rw [h _ hi.1, h _ ho]
    · rw [h _ hi.1, h _ hi.2.1]
  · rw [h _ hi]

/-- **Where every pair has sides, no opening goes wrong**, however many there are and whatever they rest on. -/
theorem all_fits_of [CommRing K] (side : K → K → K) (hside : ∀ s p, side s p * side s p = s * side s p - p) (e : Book ℕ)
    (he : ∀ i, Fillable e i) : ∃ v : ℕ → K, Fits e Set.univ v := by
  let step : ∀ i : ℕ, (∀ j, j < i → K) → K := fun i ih => fill side e i fun j => if h : j < i then ih j h else 0
  let v : ℕ → K := (wellFounded_lt (α := ℕ)).fix step
  have hv : ∀ i, v i = fill side e i v := by
    intro i
    have : v i = fill side e i fun j => if j < i then v j else 0 := by
      change (wellFounded_lt (α := ℕ)).fix step i = _
      rw [WellFounded.fix_eq]
      rfl
    rw [this]
    exact fill_congr side (he i) fun j hj => if_pos hj
  refine ⟨v, fun i _ => ?_⟩
  have hi := he i
  have e1 := hv i
  unfold Fillable at hi
  unfold fill at e1
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at hi e1
  · trivial
  · exact e1
  · exact e1
  · exact e1
  · exact eq_sub_iff_add_eq.1 e1
  · exact hi.elim
  · exact e1
  · exact hi.elim
  · obtain ⟨_, _, _, _, ne, ho⟩ := hi
    have e2 := hv o
    unfold fill at e2
    rw [ho] at e2
    dsimp only at e1 e2
    rcases lt_or_gt_of_ne ne with h | h
    · rw [if_pos h] at e1
      rw [if_neg h.not_gt] at e2
      have q := hside (v s) (v p)
      rw [← e2] at q
      exact ⟨by rw [e1]; ring, by rw [e1]; linear_combination -q⟩
    · rw [if_neg h.not_gt] at e1
      rw [if_pos h] at e2
      have q := hside (v s) (v p)
      rw [← e1] at q
      exact ⟨by rw [e2]; ring, by rw [e2]; linear_combination -q⟩
  · exact e1

/-- **So only division and definitions that go round can contradict anything.** Any book without them fits in the complex numbers, or in any
others where every equation has an answer. The book can go on for ever. -/
theorem all_fits [Field K] [IsAlgClosed K] (e : Book ℕ) (he : ∀ i, Fillable e i) : ∃ v : ℕ → K, Fits e Set.univ v := by
  have : ∀ s p : K, ∃ x : K, x * x = s * x - p := by
    intro s p
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-s) * Polynomial.X + Polynomial.C p)
      (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    refine ⟨x, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hx
    linear_combination hx
  choose side hside using this
  exact all_fits_of side hside e he

/-! ## What is left -/

/-- `1/0`. -/
def overZero : Book (Fin 3) := ![.whole 1, .whole 0, .completed .polarize 0 1]

/-- `x = x + 1`. -/
def drift : Book (Fin 3) := ![.defined 1, .closed .split 0 2, .whole 1]

/-- **These no numbers repair.** Opening gives a paradox such as `x * x = -1` new numbers to be true in. For `1/0` and `x = x + 1` there are none, in any
ring where `1` is not `0`. -/
theorem never_repaired (K : Type*) [CommRing K] [Nontrivial K] :
    (¬ ∃ v : Fin 3 → K, Fits overZero Set.univ v) ∧ ¬ ∃ v : Fin 3 → K, Fits drift Set.univ v := by
  constructor
  · rintro ⟨v, hv⟩
    have h0 : v 0 = ((1 : ℤ) : K) := hv 0 trivial
    have h1 : v 1 = ((0 : ℤ) : K) := hv 1 trivial
    have h2 : v 2 * v 1 = v 0 := hv 2 trivial
    rw [h0, h1] at h2
    simp at h2
  · rintro ⟨v, hv⟩
    have h := whole_book_possible (q := ![0]) hv
    rw [drift_nothing (e := drift) (x := 0) (d := 1) (o := 2) rfl rfl rfl (.asked ⟨0, rfl⟩)] at h
    exact h

omit [DecidableEq I] in
/-- Division fails only at `0`, and there only if something is divided. -/
theorem division_iff [Field K] (t s : K) : (∃ x : K, x * s = t) ↔ s ≠ 0 ∨ t = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases h : s = 0
    · right; rw [h, mul_zero]
    · exact .inl h
  · rintro (h | rfl)
    · exact ⟨t / s, div_mul_cancel₀ t h⟩
    · exact ⟨0, zero_mul s⟩

end Distinctions.Ledger
