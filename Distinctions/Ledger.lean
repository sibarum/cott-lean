import Distinctions.Graph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The ledger

A book of entries, kept as written. An entry says how a value is asked for and never what it is, and writing one claims nothing
about whether anything fits. An answer is every value that the entries it rests on leave possible. This is `Ledger` in
`cott-ledger`, with the readings of it that give each entry one value.

* **An answer depends only on what it rests on** (`possible_local`), so a contradiction stays where it is
  (`contradiction_stays`). Asking for the whole book to fit would lose every answer in it.
* **Growing only rules things out** (`grows_rules_out`), and once nothing asked about is open it changes nothing
  (`grows_same`).
* **Exchanging the sides of an opened pair changes no answer** (`swap_same`).
-/

namespace Distinctions.Ledger

/-- One line. The numbers in it are the lines it mentions. -/
inductive Entry (I : Type*)
  /-- Nothing written, or an unknown with no definition yet. -/
  | blank
  | whole (n : ℤ)
  /-- Both sides are known. -/
  | closed (o : Op) (left right : I)
  /-- The closing and one side are known: `x o side = total`. -/
  | completed (o : Op) (total side : I)
  /-- That many of a value, joined by `o`: `number * value`, or `value ^ number` for whole numbers. -/
  | acted (o : Op) (number value : I)
  /-- Both closings are known: one side of a pair, and the line of the other. -/
  | opened (sum product other : I)
  /-- An unknown, equal to its definition, which may mention it. -/
  | defined (as : I)

/-- A ledger: every line with what is written there. -/
abbrev Book (I : Type*) := I → Entry I

variable {I J K : Type*}

namespace Entry

/-- The lines an entry mentions. -/
def mentions : Entry I → Set I
  | blank => ∅
  | whole _ => ∅
  | closed _ l r => {l, r}
  | completed _ t s => {t, s}
  | acted _ n x => {n, x}
  | opened s p x => {s, p, x}
  | defined d => {d}

/-- Whether the value `x` fits an entry, when the other lines have the values `v`. -/
def Holds [CommRing K] (v : I → K) (x : K) : Entry I → Prop
  | blank => True
  | whole n => x = n
  | closed .split l r => x = v l + v r
  | closed .polarize l r => x = v l * v r
  | completed .split t s => x + v s = v t
  | completed .polarize t s => x * v s = v t
  | acted .split n y => x = v n * v y
  | acted .polarize n y => ∃ k : ℕ, (v n = k ∧ x = v y ^ k) ∨ (v n = -k ∧ x * v y ^ k = 1)
  | opened s p y => x + v y = v s ∧ x * v y = v p
  | defined d => x = v d

/-- The same entry with its lines renamed. -/
def map (f : I → J) : Entry I → Entry J
  | blank => blank
  | whole n => whole n
  | closed o l r => closed o (f l) (f r)
  | completed o t s => completed o (f t) (f s)
  | acted o n x => acted o (f n) (f x)
  | opened s p x => opened (f s) (f p) (f x)
  | defined d => defined (f d)

theorem mentions_map (f : I → J) (E : Entry I) : (E.map f).mentions = f '' E.mentions := by
  cases E <;> simp [map, mentions, Set.image_insert_eq]

theorem holds_map [CommRing K] (f : I → J) (E : Entry I) (v : J → K) (x : K) :
    (E.map f).Holds v x ↔ E.Holds (v ∘ f) x := by
  rcases E with _ | _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ | _ | _ <;> rfl

theorem map_map (f : I → J) {H : Type*} (g : J → H) (E : Entry I) : (E.map f).map g = E.map (g ∘ f) := by
  cases E <;> rfl

theorem map_id (E : Entry I) : E.map id = E := by cases E <;> rfl

/-- Whether an entry holds depends only on the lines it mentions. -/
theorem holds_congr [CommRing K] {E : Entry I} {v w : I → K} (h : ∀ i ∈ E.mentions, v i = w i) (x : K) :
    E.Holds v x ↔ E.Holds w x := by
  rcases E with _ | _ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _, _, _⟩ | _ | _ <;>
    simp_all [mentions, Holds]

end Entry

/-! ## What an answer rests on -/

/-- The lines a question about `S` rests on: those asked about, and whatever they mention, as far as it goes. -/
inductive Rests (e : Book I) (S : Set I) : I → Prop
  | asked {i : I} (h : i ∈ S) : Rests e S i
  | mentioned {i j : I} (h : Rests e S i) (m : j ∈ (e i).mentions) : Rests e S j

/-- The values fit every line in `S`. -/
def Fits [CommRing K] (e : Book I) (S : Set I) (v : I → K) : Prop := ∀ i ∈ S, (e i).Holds v (v i)

/-- **The answer** to a question about the lines `q`: every way they can come out together that fits all they rest on. None is
"nothing fits". -/
def Possible (K : Type*) [CommRing K] {Q : Type*} (e : Book I) (q : Q → I) : Set (Q → K) :=
  {a | ∃ v : I → K, Fits e {i | Rests e (Set.range q) i} v ∧ a = v ∘ q}

variable {e e' : Book I} {S : Set I}

theorem rests_of_agree (h : ∀ i, Rests e S i → e' i = e i) {i : I} (hi : Rests e S i) : Rests e' S i := by
  induction hi with
  | asked m => exact .asked m
  | @mentioned i j hi m ih => exact .mentioned ih (by rw [h i hi]; exact m)

theorem rests_iff_of_agree (h : ∀ i, Rests e S i → e' i = e i) (i : I) : Rests e' S i ↔ Rests e S i := by
  refine ⟨fun hi => ?_, rests_of_agree h⟩
  induction hi with
  | asked m => exact .asked m
  | @mentioned i j _ m ih => exact .mentioned ih (by rw [← h i ih]; exact m)

section Local
variable [CommRing K] {Q : Type*} {q : Q → I}

/-- **An answer depends only on what it rests on.** Two books that agree on those lines give the same answer, whatever else is in
them. -/
theorem possible_local (h : ∀ i, Rests e (Set.range q) i → e' i = e i) : Possible K e' q = Possible K e q := by
  have hr := rests_iff_of_agree h
  ext a
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, fun i hi => ?_, rfl⟩
  · rw [← h i hi]; exact hv i ((hr i).2 hi)
  · have hi' := (hr i).1 hi
    rw [h i hi']; exact hv i hi'

/-- `e'` is `e` with more written: only blank lines have changed. -/
def Grows (e e' : Book I) : Prop := ∀ i, e i ≠ .blank → e' i = e i

/-- **Growing only rules things out.** Writing on a blank line, or defining an unknown, never makes anything possible that was not. -/
theorem grows_rules_out (h : Grows e e') : Possible K e' q ⊆ Possible K e q := by
  rintro _ ⟨v, hv, rfl⟩
  have up : ∀ i, Rests e (Set.range q) i → Rests e' (Set.range q) i := by
    intro i hi
    induction hi with
    | asked m => exact .asked m
    | @mentioned i j _ m ih =>
      refine .mentioned ih ?_
      rw [h i fun hb => by simp [hb, Entry.mentions] at m]
      exact m
  refine ⟨v, fun i hi => ?_, rfl⟩
  by_cases hb : e i = .blank
  · rw [hb]; trivial
  · rw [← h i hb]; exact hv i (up i hi)

/-- **And where nothing is blank it changes nothing**: such an answer is for good. -/
theorem grows_same (h : Grows e e') (hq : ∀ i, Rests e (Set.range q) i → e i ≠ .blank) :
    Possible K e' q = Possible K e q := possible_local fun i hi => h i (hq i hi)

/-- What fits the whole book is among what is possible, but not the other way: the rest of the book may not fit. -/
theorem whole_book_possible {v : I → K} (h : Fits e Set.univ v) : v ∘ q ∈ Possible K e q :=
  ⟨v, fun i _ => h i trivial, rfl⟩

/-! ## A contradiction stays where it is -/

/-- `x = x + 1` can be written, and nothing fits it, nor anything that rests on it. -/
theorem drift_nothing [Nontrivial K] {x d o : I} (hx : e x = .defined d) (hd : e d = .closed .split x o) (ho : e o = .whole 1)
    (hq : Rests e (Set.range q) x) : Possible K e q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨v, hv, rfl⟩
  have rd : Rests e (Set.range q) d := .mentioned hq (by simp [hx, Entry.mentions])
  have ro : Rests e (Set.range q) o := .mentioned rd (by simp [hd, Entry.mentions])
  have h1 := hv x hq
  have h2 := hv d rd
  have h3 := hv o ro
  simp only [hx, hd, ho, Entry.Holds, Int.cast_one] at h1 h2 h3
  exact one_ne_zero (α := K) (by linear_combination -h1 - h2 - h3)


end Local

/-- `2 + 3` on the first three lines, and beside it `x = x + 1`. -/
def beside : Book (Fin 6) := ![.whole 2, .whole 3, .closed .split 0 1, .whole 1, .defined 5, .closed .split 4 3]

/-- **A contradiction stays where it is.** Nothing fits `x`, no values fit the whole book, and `2 + 3` is `5` and only `5`. -/
theorem contradiction_stays : Possible ℚ beside ![4] = ∅ ∧ (¬ ∃ v : Fin 6 → ℚ, Fits beside Set.univ v) ∧
    Possible ℚ beside ![2] = {![5]} := by
  have h4 : Possible ℚ beside ![4] = ∅ := drift_nothing (x := 4) (d := 5) (o := 3) rfl rfl rfl (.asked ⟨0, rfl⟩)
  refine ⟨h4, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have := whole_book_possible (q := ![4]) hv
    rw [h4] at this
    exact this
  · have r2 : Rests beside (Set.range ![2]) 2 := .asked ⟨0, rfl⟩
    have r0 : Rests beside (Set.range ![2]) 0 := .mentioned r2 (Or.inl rfl)
    have r1 : Rests beside (Set.range ![2]) 1 := .mentioned r2 (Or.inr rfl)
    have only : ∀ i, Rests beside (Set.range ![2]) i → i = 0 ∨ i = 1 ∨ i = 2 := by
      intro i hi
      induction hi with
      | asked h => obtain ⟨k, rfl⟩ := h; fin_cases k; simp
      | mentioned _ m ih =>
        rcases ih with rfl | rfl | rfl
        · exact absurd m (by simp [beside, Entry.mentions])
        · exact absurd m (by simp [beside, Entry.mentions])
        · rcases m with rfl | rfl <;> simp
    ext a
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h0 : v 0 = ((2 : ℤ) : ℚ) := hv 0 r0
      have h1 : v 1 = ((3 : ℤ) : ℚ) := hv 1 r1
      have h2 : v 2 = v 0 + v 1 := hv 2 r2
      funext k
      fin_cases k
      change v 2 = 5
      rw [h2, h0, h1]; norm_num
    · rintro rfl
      refine ⟨![2, 3, 5, 0, 0, 0], fun i hi => ?_, by funext k; fin_cases k; rfl⟩
      rcases only i hi with rfl | rfl | rfl <;> simp [beside, Entry.Holds]
      norm_num

/-! ## Books that cannot fail -/

section Plain
variable [CommRing K]

/-- Whole numbers, closings and subtraction. -/
def Entry.Plain : Entry I → Prop
  | .whole _ => True
  | .closed _ _ _ => True
  | .completed .split _ _ => True
  | _ => False

/-- **Without division, opening or unknowns nothing can go wrong.** If every line mentions only earlier ones, exactly one set of values fits
the whole book. So every contradiction, and every choice, comes from one of those three. -/
theorem plain_fits (e : Book ℕ) (plain : ∀ i, (e i).Plain) (order : ∀ i, ∀ j ∈ (e i).mentions, j < i) :
    ∃! v : ℕ → K, Fits e Set.univ v := by
  -- Any values for the lines before leave exactly one value for this one, and it depends only on them.
  have one : ∀ (E : Entry ℕ), E.Plain → ∃ f : (ℕ → K) → K, (∀ v x, E.Holds v x ↔ x = f v) ∧
      ∀ v w, (∀ j ∈ E.mentions, v j = w j) → f v = f w := by
    intro E hE
    have dep : ∀ f : (ℕ → K) → K, (∀ v x, E.Holds v x ↔ x = f v) →
        ∀ v w, (∀ j ∈ E.mentions, v j = w j) → f v = f w := fun f hf v w h =>
      (hf w _).1 ((Entry.holds_congr h _).1 ((hf v _).2 rfl))
    rcases E with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | _ | _ | _ <;> try exact hE.elim
    · exact ⟨fun _ => n, fun _ _ => Iff.rfl, dep _ fun _ _ => Iff.rfl⟩
    · exact ⟨fun v => v l + v r, fun _ _ => Iff.rfl, dep _ fun _ _ => Iff.rfl⟩
    · exact ⟨fun v => v l * v r, fun _ _ => Iff.rfl, dep _ fun _ _ => Iff.rfl⟩
    · exact ⟨fun v => v t - v s, fun _ _ => eq_sub_iff_add_eq.symm, dep _ fun _ _ => eq_sub_iff_add_eq.symm⟩
  choose f hf dep using fun i => one (e i) (plain i)
  let step : ∀ i : ℕ, (∀ j, j < i → K) → K := fun i ih => f i fun j => if h : j < i then ih j h else 0
  let v : ℕ → K := (wellFounded_lt (α := ℕ)).fix step
  have hv : ∀ i, v i = f i v := by
    intro i
    have : v i = f i fun j => if j < i then v j else 0 := by
      change (wellFounded_lt (α := ℕ)).fix step i = _
      rw [WellFounded.fix_eq]
      rfl
    rw [this]
    exact dep i _ _ fun j hj => if_pos (order i j hj)
  refine ⟨v, fun i _ => (hf i v _).2 (hv i), fun w hw => ?_⟩
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [(hf i w _).1 (hw i trivial), hv i]
    exact dep i _ _ fun j hj => ih j (order i j hj)

end Plain

/-! ## Exchanging the sides of a pair -/

section Swap

/-- The same book with its lines renamed. -/
def Book.rename (e : Book I) (σ : Equiv.Perm I) : Book I := fun i => (e (σ.symm i)).map σ

theorem rests_rename (e : Book I) (σ : Equiv.Perm I) {i : I} (h : Rests e S i) : Rests (e.rename σ) (σ '' S) (σ i) := by
  induction h with
  | asked m => exact .asked ⟨_, m, rfl⟩
  | @mentioned i j _ m ih =>
    refine .mentioned ih ?_
    rw [Book.rename, Equiv.symm_apply_apply, Entry.mentions_map]
    exact ⟨j, m, rfl⟩

theorem rename_back (e : Book I) (σ : Equiv.Perm I) : (e.rename σ).rename σ.symm = e := by
  funext i
  simp only [Book.rename, Equiv.symm_symm, Equiv.symm_apply_apply, Entry.map_map]
  rw [show (σ.symm ∘ σ : I → I) = id from funext σ.symm_apply_apply, Entry.map_id]

variable [CommRing K] {Q : Type*}

theorem possible_rename_subset (e : Book I) (σ : Equiv.Perm I) (q : Q → I) :
    Possible K (e.rename σ) (σ ∘ q) ⊆ Possible K e q := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v ∘ σ, fun i hi => ?_, rfl⟩
  have := hv (σ i) (by have := rests_rename e σ hi; rwa [← Set.range_comp] at this)
  rwa [Book.rename, Equiv.symm_apply_apply, Entry.holds_map] at this

/-- **The names of lines carry nothing.** -/
theorem possible_rename (e : Book I) (σ : Equiv.Perm I) (q : Q → I) : Possible K (e.rename σ) (σ ∘ q) = Possible K e q := by
  refine (possible_rename_subset e σ q).antisymm ?_
  have := possible_rename_subset (K := K) (e.rename σ) σ.symm (σ ∘ q)
  rwa [rename_back, ← Function.comp_assoc, show (σ.symm ∘ σ : I → I) = id from funext σ.symm_apply_apply,
    Function.id_comp] at this

variable [DecidableEq I]

/-- The pair stays as written, and everywhere else its two sides are exchanged. -/
def Book.swap (e : Book I) (a b : I) : Book I := fun i => if i = a ∨ i = b then e i else (e i).map (Equiv.swap a b)

/-- Two lines are the two sides of one opened pair, whose sum and product do not rest directly on them. -/
structure Sides (e : Book I) (a b s p : I) : Prop where
  first : e a = .opened s p b
  second : e b = .opened s p a
  sum : s ≠ a ∧ s ≠ b
  product : p ≠ a ∧ p ≠ b

theorem swap_eq_rename {a b s p : I} (h : Sides e a b s p) : e.swap a b = e.rename (Equiv.swap a b) := by
  funext i
  rw [Book.swap, Book.rename, Equiv.symm_swap]
  have hs := Equiv.swap_apply_of_ne_of_ne h.sum.1 h.sum.2
  have hp := Equiv.swap_apply_of_ne_of_ne h.product.1 h.product.2
  by_cases ha : i = a
  · subst ha; simp [h.first, h.second, Entry.map, hs, hp]
  · by_cases hb : i = b
    · subst hb; simp [h.first, h.second, Entry.map, hs, hp]
    · rw [if_neg (by simp [ha, hb]), Equiv.swap_apply_of_ne_of_ne ha hb]

/-- **Exchanging the sides of an opened pair changes no answer**, however much rests on them. So nothing in the ledger tells
which side is which. -/
theorem swap_same {a b s p : I} (h : Sides e a b s p) (q : Q → I) :
    Possible K (e.swap a b) (Equiv.swap a b ∘ q) = Possible K e q := by
  rw [swap_eq_rename h, possible_rename]

/-- Where nothing else mentions the pair, its sides can be exchanged in the answers of one book. -/
theorem either_side {a b s p : I} (h : Sides e a b s p) (free : ∀ i, i ≠ a → i ≠ b → a ∉ (e i).mentions ∧ b ∉ (e i).mentions)
    (q : Q → I) : Possible K e (Equiv.swap a b ∘ q) = Possible K e q := by
  have : e.swap a b = e := by
    funext i
    rw [Book.swap]
    split_ifs with hi
    · rfl
    · push Not at hi
      obtain ⟨ha, hb⟩ := free i hi.1 hi.2
      have fix : ∀ j ∈ (e i).mentions, Equiv.swap a b j = j := fun j hj =>
        Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hj)) (fun h => hb (h ▸ hj))
      revert fix
      cases e i <;> simp +contextual [Entry.map, Entry.mentions]
  conv_rhs => rw [← swap_same h q, this]

end Swap

/-! ## Entries that arithmetic leaves out, and entries that mention themselves -/

section Entries
variable [CommRing K] {v : I → K} {x y z d i : I}

/-- `x - x` is kept as written and reads as `0`, even where `x` could be anything. -/
theorem sub_self_reads (h : e i = .completed .split x x) (hv : (e i).Holds v (v i)) : v i = 0 := by
  rw [h] at hv; simpa [Entry.Holds] using hv

/-- `1/0`: nothing fits. -/
theorem one_over_zero [Nontrivial K] (h : e i = .completed .polarize x z) (hx : v x = 1) (hz : v z = 0) :
    ¬ (e i).Holds v (v i) := by
  rw [h]; simp [Entry.Holds, hx, hz]

/-- `0/0`: nothing is ruled out. -/
theorem zero_over_zero (h : e i = .completed .polarize x z) (hx : v x = 0) (hz : v z = 0) (w : K) : (e i).Holds v w := by
  rw [h]; simp [Entry.Holds, hx, hz]

/-- `x = m/x` is `x * x = m`, and no unit is named. -/
theorem self_over {m : I} (hx : e x = .defined d) (hd : e d = .completed .polarize m x) (h1 : (e x).Holds v (v x))
    (h2 : (e d).Holds v (v d)) : v x * v x = v m := by
  rw [hx] at h1; rw [hd] at h2
  simp only [Entry.Holds] at h1 h2
  rw [← h2, ← h1]

/-- `√2 * √3` against a separate `√6`: the same or opposite. -/
theorem same_or_opposite [IsDomain K] {r r' t t' u u' z a b c : I} (hr : (Entry.opened z a r').Holds v (v r))
    (ht : (Entry.opened z b t').Holds v (v t)) (hu : (Entry.opened z c u').Holds v (v u)) (hz : v z = 0)
    (hc : v c = -(v a * v b)) : v r * v t = v u ∨ v r * v t = -v u := by
  simp only [Entry.Holds, hz] at hr ht hu
  obtain ⟨r1, r2⟩ := hr
  obtain ⟨t1, t2⟩ := ht
  obtain ⟨u1, u2⟩ := hu
  rw [← mul_self_eq_mul_self_iff]
  rw [eq_neg_of_add_eq_zero_right r1] at r2
  rw [eq_neg_of_add_eq_zero_right t1] at t2
  rw [eq_neg_of_add_eq_zero_right u1] at u2
  linear_combination -(v t * v t) * r2 + v a * t2 + u2 + hc

end Entries

/-- `x = -1/x`. -/
def turned : Book (Fin 3) := ![.whole (-1), .defined 2, .completed .polarize 0 1]

/-- **A paradox in one reading is a value in another.** For `x = -1/x` nothing fits among the reals, and among the complex numbers
exactly the two sides of the quarter turn do. -/
theorem turned_reads : Possible ℝ turned ![1] = ∅ ∧ Possible ℂ turned ![1] = {![Complex.I], ![-Complex.I]} := by
  have r1 : Rests turned (Set.range ![1]) 1 := .asked ⟨0, rfl⟩
  have r2 : Rests turned (Set.range ![1]) 2 := .mentioned r1 rfl
  have r0 : Rests turned (Set.range ![1]) 0 := .mentioned r2 (Or.inl rfl)
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨v, hv, rfl⟩
    have h := self_over (e := turned) (x := 1) (d := 2) (m := 0) rfl rfl (hv 1 r1) (hv 2 r2)
    have h0 : v 0 = ((-1 : ℤ) : ℝ) := hv 0 r0
    rw [h0] at h
    push_cast at h
    linarith [mul_self_nonneg (v 1)]
  · ext a
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := self_over (e := turned) (x := 1) (d := 2) (m := 0) rfl rfl (hv 1 r1) (hv 2 r2)
      have h0 : v 0 = ((-1 : ℤ) : ℂ) := hv 0 r0
      rw [h0] at h
      push_cast at h
      rw [← Complex.I_mul_I, mul_self_eq_mul_self_iff] at h
      rcases h with h | h
      · left; funext k; fin_cases k; exact h
      · right; funext k; fin_cases k; exact h
    · rintro (rfl | rfl)
      · exact ⟨![-1, Complex.I, Complex.I], fun i _ => by fin_cases i <;> simp [turned, Entry.Holds],
          by funext k; fin_cases k; rfl⟩
      · exact ⟨![-1, -Complex.I, -Complex.I], fun i _ => by fin_cases i <;> simp [turned, Entry.Holds],
          by funext k; fin_cases k; rfl⟩

end Distinctions.Ledger
