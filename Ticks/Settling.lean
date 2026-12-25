import Ticks.Character
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

/-!
# When the ticks come to rest

The scalar half of `Character.heal`, on its own: `down` is any relation read as `a < b`, and a tick at `p` takes
`p` down under what is above it and then up over what is below it. `up` and `under` are the least it must be over and the
most it can be, given as what they must satisfy, so nothing here depends on how they are computed.

* **At rest is solved** (`rest_iff`): no tick anywhere changes anything exactly when every constraint holds.
* **Nothing that is settled comes undone** (`Settled.tick`): once every place below `p` is settled and `p` has ticked,
  no tick by anyone breaks it, in any order.
* **It arrives** (`settles`): where nothing is below itself, after as many rounds as the longest way up, every constraint
  holds. A round is any list of ticks that misses no place, in any order, with repeats.
* **A loop never rests** (`loop_never_rests`): `a < b < c < a` always has a tick that changes something.
-/

namespace Ticks

variable {P : Type*}

/-- What a tick at `p` gives: at least one over everything below, and moved only if it had to be. -/
structure Moved (lt : P → P → Prop) (v : P → ℤ) (p : P) (x : ℤ) : Prop where
  /-- Over everything below it. -/
  over : ∀ a, lt a p → v a < x
  /-- It rises only onto something below it. -/
  rises : v p < x → ∃ a, lt a p ∧ x = v a + 1
  /-- It falls only to get under something above it. -/
  falls : x < v p → ∃ b, lt p b ∧ v b ≤ v p
  /-- It is under everything above it, or has something directly below it. -/
  under : (∀ b, lt p b → x < v b) ∨ ∃ a, lt a p ∧ x = v a + 1

/-- One tick, at `p`: only `p` moves, and by the rule. -/
def Step [DecidableEq P] (lt : P → P → Prop) (p : P) (v w : P → ℤ) : Prop :=
  ∃ x, Moved lt v p x ∧ w = Function.update v p x

/-- Everything holds. -/
def Solved (lt : P → P → Prop) (v : P → ℤ) : Prop := ∀ a b, lt a b → v a < v b

/-- **At rest is solved.** -/
theorem rest_iff (lt : P → P → Prop) (v : P → ℤ) :
    (∀ p x, Moved lt v p x → x = v p) ∧ (∀ p, ∃ x, Moved lt v p x) ↔ Solved lt v := by
  constructor
  · rintro ⟨rest, some⟩ a b hab
    obtain ⟨x, hx⟩ := some b
    have := hx.over a hab
    rwa [rest b x hx] at this
  · intro h
    refine ⟨fun p x hx ↦ ?_, fun p ↦ ⟨v p, fun a ha ↦ h a p ha, fun hn ↦ absurd hn (lt_irrefl _),
      fun hn ↦ absurd hn (lt_irrefl _), Or.inl fun b hb ↦ h p b hb⟩⟩
    rcases lt_trichotomy x (v p) with hl | he | hg
    · obtain ⟨b, hb, hle⟩ := hx.falls hl
      exact absurd (h p b hb) (not_lt.mpr hle)
    · exact he
    · obtain ⟨a, ha, he⟩ := hx.rises hg
      have := h a p ha
      omega

/-- Every place in `S` is over everything below it. -/
def Settled (lt : P → P → Prop) (S : P → Prop) (v : P → ℤ) : Prop := ∀ p, S p → ∀ a, lt a p → v a < v p

/-- **Nothing settled comes undone**, whoever ticks next, as long as what is below something in `S` is in `S`. -/
theorem Settled.tick [DecidableEq P] {lt : P → P → Prop} {S : P → Prop} (closed : ∀ p, S p → ∀ a, lt a p → S a)
    (irr : ∀ p, ¬ lt p p) {v w : P → ℤ} (h : Settled lt S v) {q : P} (s : Step lt q v w) : Settled lt S w := by
  obtain ⟨x, hx, rfl⟩ := s
  intro p hp a ha
  by_cases hpq : p = q
  · subst hpq
    have hap : a ≠ p := fun e ↦ irr p (e ▸ ha)
    simpa [hap] using hx.over a ha
  · by_cases haq : a = q
    · subst haq
      have hle : x ≤ v a := by
        by_contra hgt
        obtain ⟨b, hb, he⟩ := hx.rises (not_le.mp hgt)
        have := h a (closed p hp a ha) b hb
        omega
      simpa [hpq] using lt_of_le_of_lt hle (h p hp a ha)
    · simpa [hpq, haq] using h p hp a ha

/-- A tick at `q` settles it, once all below it is. -/
theorem Settled.grow [DecidableEq P] {lt : P → P → Prop} {S : P → Prop} (closed : ∀ p, S p → ∀ a, lt a p → S a)
    (irr : ∀ p, ¬ lt p p) {v w : P → ℤ} (h : Settled lt S v) {q : P}
    (s : Step lt q v w) : Settled lt (fun p ↦ S p ∨ p = q) w := by
  intro p hp a ha
  rcases hp with hp | rfl
  · exact h.tick closed irr s p hp a ha
  · obtain ⟨x, hx, rfl⟩ := s
    have hap : a ≠ p := fun e ↦ irr p (e ▸ ha)
    simpa [hap] using hx.over a ha

/-- Ticks at the places of a list, in turn. -/
inductive Run [DecidableEq P] (lt : P → P → Prop) : List P → (P → ℤ) → (P → ℤ) → Prop
  | nil (v) : Run lt [] v v
  | cons {p l u v w} : Step lt p u v → Run lt l v w → Run lt (p :: l) u w

/-- After a round, one more level is settled. `level` says how high a place is, and all below it is lower. -/
theorem Settled.round [DecidableEq P] {lt : P → P → Prop} {level : P → ℕ} (hl : ∀ a b, lt a b → level a < level b) {k : ℕ}
    {l : List P} {v w : P → ℤ} (r : Run lt l v w) (S : P → Prop) (closed : ∀ p, S p → ∀ a, lt a p → S a)
    (low : ∀ p, level p < k → S p) (h : Settled lt S v) :
    Settled lt (fun p ↦ S p ∨ (level p = k ∧ p ∈ l)) w := by
  have irr : ∀ p, ¬ lt p p := fun p hp ↦ lt_irrefl _ (hl p p hp)
  induction r generalizing S with
  | nil v => intro p hp; exact h p (by simpa using hp)
  | @cons q l u v w s _ ih =>
    by_cases hq : level q = k
    · have := ih (fun p ↦ S p ∨ p = q)
        (by
          rintro p (hp | rfl) a ha
          · exact Or.inl (closed p hp a ha)
          · exact Or.inl (low a (hq ▸ hl a p ha)))
        (fun p hp ↦ Or.inl (low p hp)) (h.grow closed irr s)
      intro p hp
      refine this p ?_
      rcases hp with hp | ⟨hk, hm⟩
      · exact Or.inl (Or.inl hp)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hk, hm⟩
    · have := ih S closed low (h.tick closed irr s)
      intro p hp
      refine this p ?_
      rcases hp with hp | ⟨hk, hm⟩
      · exact Or.inl hp
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd hk hq
        · exact Or.inr ⟨hk, hm⟩

/-- Rounds in turn, each missing no place. -/
inductive Rounds [DecidableEq P] (lt : P → P → Prop) : ℕ → (P → ℤ) → (P → ℤ) → Prop
  | none (v) : Rounds lt 0 v v
  | more {k l u v w} : Rounds lt k u v → (∀ p, p ∈ l) → Run lt l v w → Rounds lt (k + 1) u w

theorem Rounds.settled [DecidableEq P] {lt : P → P → Prop} {level : P → ℕ} (hl : ∀ a b, lt a b → level a < level b)
    {k : ℕ} {v w : P → ℤ} (r : Rounds lt k v w) : Settled lt (fun p ↦ level p < k) w := by
  induction r with
  | none v => intro p hp; exact absurd hp (Nat.not_lt_zero _)
  | @more k l u v w _ all run ih =>
    have := Settled.round hl run _ (fun p hp a ha ↦ (hl a p ha).trans hp) (fun p hp ↦ hp) ih
    intro p hp
    exact this p ((Nat.lt_succ_iff_lt_or_eq.mp hp).imp id fun e ↦ ⟨e, all p⟩)

/-- **It arrives**, from any coordinates, whatever the order of ticks within a round. -/
theorem settles [DecidableEq P] {lt : P → P → Prop} {level : P → ℕ} (hl : ∀ a b, lt a b → level a < level b) {k : ℕ}
    (top : ∀ p, level p < k) {v w : P → ℤ} (r : Rounds lt k v w) : Solved lt w :=
  fun a b hab ↦ r.settled hl b (top b) a hab

/-- **A loop never rests**: three places each under the next cannot be solved, so by `rest_iff` a tick is always due. -/
theorem loop_never_rests {lt : P → P → Prop} {a b c : P} (ab : lt a b) (bc : lt b c) (ca : lt c a) (v : P → ℤ) :
    ¬ Solved lt v := by
  intro h
  have := h a b ab
  have := h b c bc
  have := h c a ca
  omega

/-- Only order matters: any relabelling that keeps order keeps what is solved. -/
theorem solved_relabel {lt : P → P → Prop} {f : ℤ → ℤ} (hf : StrictMono f) (v : P → ℤ) :
    Solved lt (f ∘ v) ↔ Solved lt v := by
  simp [Solved, hf.lt_iff_lt]

/-! ### The rule itself is one of these -/

/-- Down under the `highs`, then up over the `lows`. -/
def clamp (lows highs : List ℤ) (x : ℤ) : ℤ := lows.foldl max (highs.foldl min x)

theorem foldl_max_ge (l : List ℤ) (x : ℤ) : x ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => exact (le_max_left x a).trans (ih _)

theorem foldl_max_mem (l : List ℤ) (x a : ℤ) (h : a ∈ l) : a ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_max_right x a).trans (foldl_max_ge l _)
    · exact ih _ h

theorem foldl_max_is (l : List ℤ) (x : ℤ) : l.foldl max x = x ∨ l.foldl max x ∈ l := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max x b) with h | h
    · rcases max_choice x b with e | e <;> rw [h, e] <;> simp
    · exact Or.inr (Or.inr h)

theorem foldl_min_eq (l : List ℤ) (x : ℤ) : l.foldl min x = -((l.map (- ·)).foldl max (-x)) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, neg_inf]

/-- **`clamp` moves by the rule**, when the lows are one over each place below, and the highs one under each above. -/
theorem clamp_moved (lt : P → P → Prop) (v : P → ℤ) (p : P) (lows highs : List ℤ)
    (hl : ∀ x, x ∈ lows ↔ ∃ a, lt a p ∧ x = v a + 1) (hh : ∀ x, x ∈ highs ↔ ∃ b, lt p b ∧ x = v b - 1) :
    Moved lt v p (clamp lows highs (v p)) := by
  set m := highs.foldl min (v p) with hm
  have mle : m ≤ v p := by
    have := foldl_max_ge (highs.map (- ·)) (-(v p))
    rw [hm, foldl_min_eq]; omega
  have mlt : ∀ b, lt p b → m < v b := by
    intro b h
    have := foldl_max_mem (highs.map (- ·)) (-(v p)) (-(v b - 1)) (List.mem_map_of_mem ((hh _).mpr ⟨b, h, rfl⟩))
    rw [hm, foldl_min_eq]; omega
  have mis : m = v p ∨ ∃ b, lt p b ∧ m = v b - 1 := by
    rcases foldl_max_is (highs.map (- ·)) (-(v p)) with h | h
    · left; rw [hm, foldl_min_eq]; omega
    · right
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      obtain ⟨b, hb, e'⟩ := (hh y).mp hy
      refine ⟨b, hb, ?_⟩
      rw [hm, foldl_min_eq]; omega
  have is := foldl_max_is lows m
  change Moved lt v p (lows.foldl max m)
  constructor
  · intro a h
    have := foldl_max_mem lows m (v a + 1) ((hl _).mpr ⟨a, h, rfl⟩)
    omega
  · intro h
    rcases is with e | e
    · omega
    · exact (hl _).mp e
  · intro h
    have := foldl_max_ge lows m
    rcases mis with e | ⟨b, hb', e⟩
    · omega
    · exact ⟨b, hb', by omega⟩
  · rcases is with e | e
    · left; intro b h; rw [e]; exact mlt b h
    · right; exact (hl _).mp e

namespace Character


theorem mem_around (c : Character) (p q : Obs) (r : Rel) :
    (r, q) ∈ c.around p ↔ ∃ k ∈ c.drawn, (k.a = p ∧ r = k.rel ∧ q = k.b) ∨ (k.b = p ∧ r = k.rel.flip ∧ q = k.a) := by
  simp only [around, List.mem_flatMap, List.mem_append]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · split <;> simp_all
  · split <;> simp_all

theorem around_flip (c : Character) (p q : Obs) (r : Rel) : (r, q) ∈ c.around p ↔ (r.flip, p) ∈ c.around q := by
  have ff : ∀ s : Rel, s.flip.flip = s := fun s ↦ by cases s <;> rfl
  rw [mem_around, mem_around]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, ff _, rfl⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr ⟨h3.symm, by rw [← h2, ff], h1.symm⟩
    · exact Or.inl ⟨h3.symm, by rw [← ff r, h2, ff], h1.symm⟩

/-- What a character has drawn `a` to be under. -/
def Under (c : Character) (a b : Obs) : Prop := (Rel.gt, a) ∈ c.around b

/-- **The tick a character really takes is the one these theorems are about**, at any place it has drawn no `=` on. -/
theorem heal_moved (c : Character) (p : Obs) (h : ∀ q, (Rel.eq, q) ∉ c.around p) :
    Moved c.Under (fun q ↦ (c.read q).scalar) p (c.healScalar p) := by
  refine clamp_moved _ _ _ _ _ (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [List.mem_filterMap, Under]
    constructor
    · rintro ⟨⟨r, q⟩, hm, e⟩
      cases r <;> simp at e
      · exact ⟨q, hm, e.symm⟩
      · exact absurd hm (h q)
    · rintro ⟨a, hm, rfl⟩
      exact ⟨(_, a), hm, rfl⟩
  · simp only [List.mem_filterMap, Under]
    constructor
    · rintro ⟨⟨r, q⟩, hm, e⟩
      cases r <;> simp at e
      · exact ⟨q, (c.around_flip p q _).mp hm, e.symm⟩
      · exact absurd hm (h q)
    · rintro ⟨b, hm, rfl⟩
      exact ⟨(.lt, b), (c.around_flip p b _).mpr hm, rfl⟩

end Character

end Ticks
