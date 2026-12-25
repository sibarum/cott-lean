import Distinctions.Around

/-!
# Finding every zero ends

`zeros` in `cott-ledger` finds the zeros of a polynomial by counting. It doubles a box until all of them are inside, then cuts boxes in two until
each holds one zero and is small enough. `Around.lean` proves the counts. Here is the search.

* **Repeats can be divided out first** (`once_roots`): the same zeros are left, each once.
* **Doubling ends** (`doubling_ends`).
* **A cut can always be made** (`shares_end`). If a zero is on it, it is moved a little to one side. Each zero blocks one place only.
* **The search ends** (`search_ends`), whatever places between `7/16` and `9/16` are chosen for the cuts.
* **What it ends with is right** (`search_finds`): every box is small enough and holds one zero, and every zero is in exactly one box.
-/

set_option linter.unnecessarySeqFocus false

namespace Distinctions.Finding

open Complex Polynomial Distinctions.Around

/-! ## Boxes -/

/-- A box, by its sides. -/
structure Box where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ

namespace Box

variable (b : Box)

def across : ℝ := b.x₁ - b.x₀

def up : ℝ := b.y₁ - b.y₀

/-- It has some width and some height. -/
def Proper : Prop := b.x₀ < b.x₁ ∧ b.y₀ < b.y₁

/-- Inside, and not on an edge. -/
def In (r : ℂ) : Prop := (b.x₀ < r.re ∧ r.re < b.x₁) ∧ b.y₀ < r.im ∧ r.im < b.y₁

/-- Inside or on an edge. -/
def Reaches (r : ℂ) : Prop := (b.x₀ ≤ r.re ∧ r.re ≤ b.x₁) ∧ b.y₀ ≤ r.im ∧ r.im ≤ b.y₁

open Classical in
/-- The first part, cut across the longer way with this share in it. -/
noncomputable def first (s : ℝ) : Box :=
  if b.up ≤ b.across then ⟨b.x₀, b.x₀ + b.across * s, b.y₀, b.y₁⟩ else ⟨b.x₀, b.x₁, b.y₀, b.y₀ + b.up * s⟩

open Classical in
/-- The rest. -/
noncomputable def second (s : ℝ) : Box :=
  if b.up ≤ b.across then ⟨b.x₀ + b.across * s, b.x₁, b.y₀, b.y₁⟩ else ⟨b.x₀, b.x₁, b.y₀ + b.up * s, b.y₁⟩

end Box

/-- No zero of `f` is on an edge. -/
def Clear (f : ℂ[X]) (b : Box) : Prop := ∀ r ∈ f.roots, b.Reaches r → b.In r

/-- How many zeros are inside. -/
noncomputable def holds (f : ℂ[X]) (b : Box) : ℕ := inside f b.x₀ b.x₁ b.y₀ b.y₁

/-- **This is what the code tests**: it can go round the box without meeting a zero. Then the count is `holds`, by `box_count`. -/
theorem clear_iff {f : ℂ[X]} (f0 : f ≠ 0) {b : Box} (hb : b.Proper) :
    Clear f b ↔ ∀ i < 4, Misses f (box b.x₀ b.x₁ b.y₀ b.y₁ i) (box b.x₀ b.x₁ b.y₀ b.y₁ (i + 1)) := by
  obtain ⟨x₀, x₁, y₀, y₁⟩ := b
  obtain ⟨hx, hy⟩ := hb
  simp only at hx hy ⊢
  have px := sub_pos.2 hx
  have py := sub_pos.2 hy
  constructor
  · intro h i hi t ht e
    have h := h _ ((mem_roots f0).2 e)
    obtain ⟨t0, t1⟩ := ht
    have a1 := mul_nonneg t0 px.le
    have a2 := mul_nonneg t0 py.le
    have a3 := mul_nonneg (sub_nonneg.2 t1) px.le
    have a4 := mul_nonneg (sub_nonneg.2 t1) py.le
    interval_cases i <;> simp [box, Box.In, Box.Reaches] at h
    · linarith [h (by linarith) (by linarith)]
    · linarith [h hx.le (by linarith)]
    · linarith [h (by linarith) (by linarith)]
    · linarith [h hx.le (by linarith)]
  · rintro hm r hr ⟨⟨o1, o2⟩, o3, o4⟩
    have root : f.eval r = 0 := (mem_roots f0).1 hr
    by_contra h
    have : r.re = x₀ ∨ r.re = x₁ ∨ r.im = y₀ ∨ r.im = y₁ := by
      simp only [Box.In] at h o1 o2 o3 o4
      grind
    simp only at o1 o2 o3 o4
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

open Classical in
theorem holds_card {f : ℂ[X]} (nd : f.roots.Nodup) (b : Box) : holds f b = (f.roots.toFinset.filter b.In).card := by
  unfold holds inside
  rw [← Multiset.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext r
  simp [Box.In]

/-! ## Cutting -/

variable {f : ℂ[X]} {b : Box} {s : ℝ}

/-- A share the code may cut at. -/
def Fair (s : ℝ) : Prop := 7 / 16 ≤ s ∧ s ≤ 9 / 16

theorem between {a l : ℝ} (hl : 0 < l) (hs : Fair s) : a < a + l * s ∧ a + l * s < a + l := by
  obtain ⟨h1, h2⟩ := hs
  constructor <;> nlinarith

theorem cut_proper (hb : b.Proper) (hs : Fair s) : (b.first s).Proper ∧ (b.second s).Proper := by
  obtain ⟨x₀, x₁, y₀, y₁⟩ := b
  obtain ⟨hx, hy⟩ := hb
  simp only at hx hy
  have m := between (a := x₀) (sub_pos.2 hx) hs
  have n := between (a := y₀) (sub_pos.2 hy) hs
  rw [add_sub_cancel] at m n
  unfold Box.first Box.second
  split_ifs <;> simp only [Box.Proper, Box.across, Box.up] <;> tauto

/-- Both parts are smaller, by a fixed share of what there was. -/
theorem cut_smaller (hb : b.Proper) (hs : Fair s) :
    (b.first s).across + (b.first s).up ≤ 25 / 32 * (b.across + b.up) ∧
      (b.second s).across + (b.second s).up ≤ 25 / 32 * (b.across + b.up) := by
  obtain ⟨x₀, x₁, y₀, y₁⟩ := b
  obtain ⟨hx, hy⟩ := hb
  obtain ⟨h1, h2⟩ := hs
  have px := sub_pos.2 hx
  have py := sub_pos.2 hy
  unfold Box.first Box.second
  split_ifs with h <;> simp only [Box.across, Box.up] at * <;> constructor <;> nlinarith

/-- With no zero on the cut, each zero inside is in exactly one part. -/
theorem cut_splits (hb : b.Proper) (hs : Fair s) (hc : Clear f (b.first s)) {r : ℂ} (hr : r ∈ f.roots) :
    (b.In r ↔ (b.first s).In r ∨ (b.second s).In r) ∧ ¬ ((b.first s).In r ∧ (b.second s).In r) := by
  have hc := hc r hr
  obtain ⟨x₀, x₁, y₀, y₁⟩ := b
  obtain ⟨hx, hy⟩ := hb
  simp only at hx hy
  have m := between (a := x₀) (sub_pos.2 hx) hs
  have n := between (a := y₀) (sub_pos.2 hy) hs
  rw [add_sub_cancel] at m n
  unfold Box.first Box.second at *
  split_ifs at * <;> simp only [Box.In, Box.Reaches, Box.across, Box.up] at *
  · generalize x₀ + (x₁ - x₀) * s = k at *
    grind
  · generalize y₀ + (y₁ - y₀) * s = k at *
    grind

/-- If the first part is clear, so is the rest. -/
theorem second_clear (hb : b.Proper) (hs : Fair s) (h : Clear f b) (hc : Clear f (b.first s)) : Clear f (b.second s) := by
  intro r hr
  have hc := hc r hr
  have h := h r hr
  obtain ⟨x₀, x₁, y₀, y₁⟩ := b
  obtain ⟨hx, hy⟩ := hb
  simp only at hx hy
  have m := between (a := x₀) (sub_pos.2 hx) hs
  have n := between (a := y₀) (sub_pos.2 hy) hs
  rw [add_sub_cancel] at m n
  unfold Box.first Box.second at *
  split_ifs at * <;> simp only [Box.In, Box.Reaches, Box.across, Box.up] at *
  · generalize x₀ + (x₁ - x₀) * s = k at *
    grind
  · generalize y₀ + (y₁ - y₀) * s = k at *
    grind

theorem cut_holds (nd : f.roots.Nodup) (hb : b.Proper) (hs : Fair s) (hc : Clear f (b.first s)) :
    holds f b = holds f (b.first s) + holds f (b.second s) := by
  classical
  simp only [holds_card nd, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := cut_splits hb hs hc (Multiset.mem_toFinset.1 hr)
  by_cases a : (b.first s).In r <;> by_cases c : (b.second s).In r <;> simp_all

/-! ## Where to cut -/

/-- The shares the code tries: the middle, then a sixteenth to each side, then half of that, and so on. -/
noncomputable def shares : ℕ → ℝ
  | 0 => 1 / 2
  | i + 1 => if i % 2 = 0 then 1 / 2 + 1 / 2 ^ (4 + i / 2) else 1 / 2 - 1 / 2 ^ (4 + i / 2)

theorem shares_fair (i : ℕ) : Fair (shares i) := by
  cases i with
  | zero => constructor <;> norm_num [shares]
  | succ i =>
    have p : (0 : ℝ) < 1 / 2 ^ (4 + i / 2) := by positivity
    have q : (1 : ℝ) / 2 ^ (4 + i / 2) ≤ 1 / 16 := by
      rw [pow_add]
      have : (1 : ℝ) ≤ 2 ^ (i / 2) := one_le_pow₀ (by norm_num)
      apply one_div_le_one_div_of_le <;> linarith
    simp only [shares]
    split_ifs <;> constructor <;> linarith

/-- **A cut can always be made.** Some share the code tries has no zero on the cut. -/
theorem shares_end (hb : b.Proper) (h : Clear f b) : ∃ i, Clear f (b.first (shares i)) := by
  classical
  by_contra c
  push Not at c
  -- A zero that is in the way says which share it was.
  let at' : ℂ → ℝ := fun r => if b.up ≤ b.across then (r.re - b.x₀) / b.across else (r.im - b.y₀) / b.up
  have ax : 0 < b.across := sub_pos.2 hb.1
  have uy : 0 < b.up := sub_pos.2 hb.2
  have way : ∀ i, shares i ∈ f.roots.toFinset.image at' := by
    intro i
    have ci := c i
    unfold Clear at ci
    push Not at ci
    obtain ⟨r, hr, r1, r2⟩ := ci
    refine Finset.mem_image.2 ⟨r, Multiset.mem_toFinset.2 hr, ?_⟩
    have hb' := h r hr
    have m := between (a := b.x₀) ax (shares_fair i)
    have n := between (a := b.y₀) uy (shares_fair i)
    rw [show b.x₀ + b.across = b.x₁ by simp [Box.across]] at m
    rw [show b.y₀ + b.up = b.y₁ by simp [Box.up]] at n
    simp only [at']
    unfold Box.first at r1 r2
    split_ifs at * <;> simp only [Box.In, Box.Reaches] at *
    · have : r.re = b.x₀ + b.across * shares i := by
        generalize b.x₀ + b.across * shares i = k at *
        grind
      rw [this]; field_simp; ring
    · have : r.im = b.y₀ + b.up * shares i := by
        generalize b.y₀ + b.up * shares i = k at *
        grind
      rw [this]; field_simp; ring
  have inj : Function.Injective fun k : ℕ => shares (2 * k + 1) := by
    intro j k e
    have v : ∀ k, shares (2 * k + 1) = 1 / 2 + 1 / 2 ^ (4 + k) := fun k => by
      simp only [shares]
      rw [if_pos (by omega), Nat.mul_div_cancel_left k (by norm_num)]
    simp only [v, add_right_inj, one_div, inv_inj] at e
    have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) e
    omega
  exact Set.infinite_range_of_injective inj ((Finset.finite_toSet _).subset (by rintro _ ⟨k, rfl⟩; exact way _))

/-! ## The search -/

/-- Boxes still to be looked at, each with its count, and boxes that are done. -/
abbrev State := List (Box × ℕ) × List Box

/-- One round. An empty box is dropped, a small one with one zero is done, and any other is cut in two. Only the first part is counted. -/
inductive Step (f : ℂ[X]) (ε : ℝ) : State → State → Prop
  | drop {b l o} : Step f ε ((b, 0) :: l, o) (l, o)
  | done {b l o} : b.across ≤ ε → b.up ≤ ε → Step f ε ((b, 1) :: l, o) (l, b :: o)
  | cut {b l o} {n : ℕ} {s : ℝ} : n ≠ 0 → ¬ (n = 1 ∧ b.across ≤ ε ∧ b.up ≤ ε) → Fair s → Clear f (b.first s) →
      Step f ε ((b, n) :: l, o) ((b.first s, holds f (b.first s)) :: (b.second s, n - holds f (b.first s)) :: l, o)

/-- What stays true of a box that is still to be looked at. -/
def Good (f : ℂ[X]) (p : Box × ℕ) : Prop := p.1.Proper ∧ Clear f p.1 ∧ p.2 = holds f p.1

theorem cut_good (nd : f.roots.Nodup) {n : ℕ} (h : Good f (b, n)) (hs : Fair s) (hc : Clear f (b.first s)) :
    Good f (b.first s, holds f (b.first s)) ∧ Good f (b.second s, n - holds f (b.first s)) := by
  obtain ⟨hb, h1, h2⟩ := h
  refine ⟨⟨(cut_proper hb hs).1, hc, rfl⟩, (cut_proper hb hs).2, second_clear hb hs h1 hc, ?_⟩
  simp only at h2 ⊢
  rw [h2, cut_holds nd hb hs hc, Nat.add_sub_cancel_left]

/-- Zeros that differ are some way apart, so a small enough box holds no more than one. -/
theorem apart (nd : f.roots.Nodup) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ b : Box, b.Proper → b.across + b.up < d → holds f b ≤ 1 ∧ b.across ≤ ε ∧ b.up ≤ ε := by
  classical
  have key : ∀ x ∈ (f.roots.toFinset ×ˢ f.roots.toFinset : Finset (ℂ × ℂ)), ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0),
      x.1 ≠ x.2 → d < ‖x.1 - x.2‖ := by
    intro x _
    by_cases e : x.1 = x.2
    · simp [e]
    · filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 e))] with d hd _ using hd.2
  obtain ⟨d, h, hd⟩ := (((Finset.eventually_all _).2 key).and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨d, hd.1, fun b hb hs => ?_⟩
  have ax : 0 < b.across := sub_pos.2 hb.1
  have uy : 0 < b.up := sub_pos.2 hb.2
  refine ⟨?_, by linarith [hd.2], by linarith [hd.2]⟩
  rw [holds_card nd, Finset.card_le_one]
  intro r hr r' hr'
  rw [Finset.mem_filter] at hr hr'
  by_contra ne
  have far := h (r, r') (Finset.mem_product.2 ⟨hr.1, hr'.1⟩) ne
  obtain ⟨-, ⟨a1, a2⟩, a3, a4⟩ := hr
  obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hr'
  have n := norm_le_abs_re_add_abs_im (r - r')
  have re : |(r - r').re| < b.across := by rw [sub_re, abs_lt, Box.across]; constructor <;> linarith
  have im : |(r - r').im| < b.up := by rw [sub_im, abs_lt, Box.up]; constructor <;> linarith
  simp only at far
  linarith

/-- **The search ends.** From boxes with no zero on an edge, no run of rounds goes on for ever, wherever the cuts are made. -/
theorem search_ends (nd : f.roots.Nodup) {ε : ℝ} (hε : 0 < ε) {l : List (Box × ℕ)} (hl : ∀ p ∈ l, Good f p) (o : List Box) :
    Acc (fun x y => Step f ε y x) (l, o) := by
  obtain ⟨d, hd, small⟩ := apart nd hε
  have one : ∀ m : ℕ, ∀ p : Box × ℕ, Good f p → p.1.across + p.1.up < d * (32 / 25) ^ m → ∀ l : List (Box × ℕ),
      (∀ o, Acc (fun x y => Step f ε y x) (l, o)) → ∀ o, Acc (fun x y => Step f ε y x) (p :: l, o) := by
    intro m
    induction m with
    | zero =>
      rintro ⟨b, n⟩ ⟨hb, -, hn⟩ hs l hl o
      obtain ⟨h1, h2, h3⟩ := small b hb (by simpa using hs)
      simp only at hn
      refine Acc.intro _ fun y hy => ?_
      cases hy with
      | drop => exact hl o
      | done => exact hl _
      | cut n0 big => exact absurd ⟨by omega, h2, h3⟩ big
    | succ m ih =>
      rintro ⟨b, n⟩ hg hs l hl o
      refine Acc.intro _ fun y hy => ?_
      cases hy with
      | drop => exact hl o
      | done => exact hl _
      | cut n0 big fair hc =>
        obtain ⟨g1, g2⟩ := cut_good nd hg fair hc
        obtain ⟨s1, s2⟩ := cut_smaller hg.1 fair
        rw [pow_succ] at hs
        simp only at hs
        exact ih _ g1 (by simp only; linarith) _ (ih _ g2 (by simp only; linarith) _ hl) o
  induction l generalizing o with
  | nil => exact Acc.intro _ fun y hy => by cases hy
  | cons p l ih =>
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((p.1.across + p.1.up) / d) (by norm_num : (1 : ℝ) < 32 / 25)
    rw [div_lt_iff₀ hd] at hm
    exact one m p (hl p List.mem_cons_self) (by linarith) l (fun o => ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) o) o

/-- While there is a box to look at there is a round to do, at a share the code tries. -/
theorem goes_on {ε : ℝ} {p : Box × ℕ} (hp : Good f p) (l : List (Box × ℕ)) (o : List Box) : ∃ y, Step f ε (p :: l, o) y := by
  obtain ⟨b, n⟩ := p
  by_cases n0 : n = 0
  · subst n0; exact ⟨_, .drop⟩
  by_cases big : n = 1 ∧ b.across ≤ ε ∧ b.up ≤ ε
  · obtain ⟨rfl, h1, h2⟩ := big; exact ⟨_, .done h1 h2⟩
  obtain ⟨i, hi⟩ := shares_end hp.1 hp.2.1
  exact ⟨_, .cut n0 big (shares_fair i) hi⟩

open Classical in
/-- How many of the boxes, done or not, a point is in. -/
noncomputable def times (r : ℂ) (x : State) : ℕ := (x.1.map fun p => if p.1.In r then 1 else 0).sum + (x.2.map fun b => if b.In r then 1 else 0).sum

/-- What stays true of the whole search. -/
def Sound (f : ℂ[X]) (ε : ℝ) (x : State) : Prop :=
  (∀ p ∈ x.1, Good f p) ∧ ∀ b ∈ x.2, b.across ≤ ε ∧ b.up ≤ ε ∧ holds f b = 1

theorem step_sound (nd : f.roots.Nodup) {ε : ℝ} {x y : State} (h : Step f ε x y) (hx : Sound f ε x) :
    Sound f ε y ∧ ∀ r ∈ f.roots, times r y = times r x := by
  classical
  obtain ⟨h1, h2⟩ := hx
  cases h with
  | @drop b l o =>
    refine ⟨⟨fun p hp => h1 p (List.mem_cons_of_mem _ hp), h2⟩, fun r hr => ?_⟩
    have e := (h1 _ List.mem_cons_self).2.2
    simp only [holds_card nd] at e
    have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 e.symm) (Multiset.mem_toFinset.2 hr)
    simp [times, this]
  | @done b l o ha hu =>
    refine ⟨⟨fun p hp => h1 p (List.mem_cons_of_mem _ hp), fun c hc => ?_⟩, fun r _ => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨ha, hu, (h1 _ List.mem_cons_self).2.2.symm⟩
      · exact h2 c hc
    · simp only [times, List.map_cons, List.sum_cons]; ring
  | @cut b l o n s n0 big fair hc =>
    have g := h1 _ List.mem_cons_self
    obtain ⟨g1, g2⟩ := cut_good nd g fair hc
    refine ⟨⟨fun p hp => ?_, h2⟩, fun r hr => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact g1
      rcases List.mem_cons.1 hp with rfl | hp
      · exact g2
      · exact h1 p (List.mem_cons_of_mem _ hp)
    · obtain ⟨s1, s2⟩ := cut_splits g.1 fair hc hr
      simp only at s1 s2
      simp only [times, List.map_cons, List.sum_cons]
      by_cases a : (b.first s).In r <;> by_cases c : (b.second s).In r <;> simp_all

/-- **The search ends, and what it ends with is right.** Start with a box that has no zero on its edge. However the cuts are made, the search
goes on until no box is left to look at. Then every box found is small enough and holds one zero, and every zero that was inside is in exactly
one of them. -/
theorem search_finds (nd : f.roots.Nodup) {ε : ℝ} (hε : 0 < ε) (hb : b.Proper) (hc : Clear f b) :
    Acc (fun x y => Step f ε y x) ([(b, holds f b)], []) ∧
      (∃ o, Relation.ReflTransGen (Step f ε) ([(b, holds f b)], []) ([], o)) ∧
      ∀ x, Relation.ReflTransGen (Step f ε) ([(b, holds f b)], []) x → (¬ ∃ y, Step f ε x y) →
        x.1 = [] ∧ (∀ c ∈ x.2, c.across ≤ ε ∧ c.up ≤ ε ∧ holds f c = 1) ∧ ∀ r ∈ f.roots, b.In r → times r ([], x.2) = 1 := by
  classical
  have start : Sound f ε ([(b, holds f b)], []) := ⟨by simpa using ⟨hb, hc, rfl⟩, by simp⟩
  have acc := search_ends nd hε start.1 []
  have keep : ∀ x, Relation.ReflTransGen (Step f ε) ([(b, holds f b)], []) x →
      Sound f ε x ∧ ∀ r ∈ f.roots, times r x = times r ([(b, holds f b)], []) := by
    intro x hx
    induction hx with
    | refl => exact ⟨start, fun _ _ => rfl⟩
    | tail _ h ih =>
      obtain ⟨a, e⟩ := step_sound nd h ih.1
      exact ⟨a, fun r hr => (e r hr).trans (ih.2 r hr)⟩
  have stop : ∀ x, Sound f ε x → (¬ ∃ y, Step f ε x y) → x.1 = [] := by
    rintro ⟨_ | ⟨p, l⟩, o⟩ hx no
    · rfl
    · exact absurd (goes_on (hx.1 p List.mem_cons_self) l o) no
  refine ⟨acc, ?_, fun x hx no => ?_⟩
  · have run : ∀ x, Acc (fun x y => Step f ε y x) x → Sound f ε x → ∃ o, Relation.ReflTransGen (Step f ε) x ([], o) := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro sx
        by_cases go : ∃ y, Step f ε x y
        · obtain ⟨y, hy⟩ := go
          obtain ⟨o, ho⟩ := ih y hy (step_sound nd hy sx).1
          exact ⟨o, .head hy ho⟩
        · have e := stop x sx go
          obtain ⟨l, o⟩ := x
          simp only at e
          subst e
          exact ⟨o, .refl⟩
    exact run _ acc start
  · obtain ⟨sx, tx⟩ := keep x hx
    have e := stop x sx no
    refine ⟨e, sx.2, fun r hr hin => ?_⟩
    have := tx r hr
    obtain ⟨l, o⟩ := x
    simp only at e
    subst e
    rw [this]
    simp [times, hin]

/-! ## The first box -/

/-- The box the code starts from, after doubling it `k` times. -/
noncomputable def around (k : ℕ) : Box := ⟨-2 ^ k, 2 ^ k, -2 ^ k, 2 ^ k⟩

theorem around_proper (k : ℕ) : (around k).Proper := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  constructor <;> simp only [around] <;> linarith

/-- **Doubling ends.** Some box has nothing on its edge and as many zeros inside as there are. -/
theorem doubling_ends (f : ℂ[X]) : ∃ k, Clear f (around k) ∧ holds f (around k) = f.natDegree := by
  classical
  obtain ⟨M, hM⟩ := (f.roots.toFinset.finite_toSet.image fun r => ‖r‖).bddAbove
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have all : ∀ r ∈ f.roots, (around k).In r := by
    intro r hr
    have h : ‖r‖ ≤ M := hM ⟨r, by simpa using hr, rfl⟩
    have a := abs_lt.1 ((abs_re_le_norm r).trans_lt (h.trans_lt hk))
    have c := abs_lt.1 ((abs_im_le_norm r).trans_lt (h.trans_lt hk))
    exact ⟨a, c⟩
  refine ⟨k, fun r hr _ => all r hr, ?_⟩
  unfold holds inside
  rw [← splits_iff_card_roots.1 (IsAlgClosed.splits f)]
  congr 1
  exact Multiset.filter_eq_self.2 fun r hr => all r hr

/-- When the code stops doubling, every zero is inside. -/
theorem all_inside {b : Box} (h : holds f b = f.natDegree) : ∀ r ∈ f.roots, b.In r := by
  classical
  rw [holds, inside, ← splits_iff_card_roots.1 (IsAlgClosed.splits f)] at h
  exact fun r hr => Multiset.filter_eq_self.1 (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) h.ge) r hr

/-! ## Dividing out repeats -/

/-- **What is left after dividing out what `f` shares with its slope has the same zeros, each once.** -/
theorem once_roots {f d g : ℂ[X]} (f0 : f ≠ 0) (hf : f = d * g) (hd : d ∣ derivative f)
    (greatest : ∀ e, e ∣ f → e ∣ derivative f → e ∣ d) : g.roots = f.roots.dedup := by
  classical
  have dg : d * g ≠ 0 := hf ▸ f0
  have d0 := left_ne_zero_of_mul dg
  ext r
  rw [Multiset.count_dedup]
  have c : f.roots.count r = d.roots.count r + g.roots.count r := by rw [hf, roots_mul dg, Multiset.count_add]
  split_ifs with hr
  · have root : f.IsRoot r := (mem_roots f0).1 hr
    have s := derivative_rootMultiplicity_of_root root
    have pos : 0 < f.rootMultiplicity r := (rootMultiplicity_pos f0).2 root
    have f'0 : derivative f ≠ 0 := by
      intro h
      have := derivative_eq_zero.1 h
      obtain ⟨a, ha⟩ := natDegree_eq_zero.1 this
      rw [← ha] at root f0
      rw [IsRoot, eval_C] at root
      exact f0 (by rw [root, C_0])
    have up : d.rootMultiplicity r ≤ f.rootMultiplicity r - 1 := by
      rw [← s]
      exact (le_rootMultiplicity_iff f'0).2 ((pow_rootMultiplicity_dvd d r).trans hd)
    have down : f.rootMultiplicity r - 1 ≤ d.rootMultiplicity r := by
      refine (le_rootMultiplicity_iff d0).2 (greatest _ ?_ ?_)
      · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd f r)
      · rw [← s]; exact pow_rootMultiplicity_dvd _ r
    simp only [count_roots] at c ⊢
    omega
  · rw [Multiset.count_eq_zero_of_notMem hr] at c
    omega

/-- **`zeros` always ends**, and finds every zero once. Divide out the repeats, double a box until it holds them all, and search it: the search ends, and
the boxes it ends with are small enough and hold one zero each, with every zero of `f` in exactly one. -/
theorem zeros_end {f d g : ℂ[X]} (f0 : f ≠ 0) (hf : f = d * g) (hd : d ∣ derivative f)
    (greatest : ∀ e, e ∣ f → e ∣ derivative f → e ∣ d) {ε : ℝ} (hε : 0 < ε) :
    (∃ k, Clear g (around k) ∧ holds g (around k) = g.natDegree) ∧
      ∀ k, Clear g (around k) → holds g (around k) = g.natDegree →
        Acc (fun x y => Step g ε y x) ([(around k, g.natDegree)], []) ∧
        (∃ o, Relation.ReflTransGen (Step g ε) ([(around k, g.natDegree)], []) ([], o)) ∧
        ∀ x, Relation.ReflTransGen (Step g ε) ([(around k, g.natDegree)], []) x → (¬ ∃ y, Step g ε x y) →
          x.1 = [] ∧ (∀ c ∈ x.2, c.across ≤ ε ∧ c.up ≤ ε ∧ holds g c = 1) ∧ ∀ r, f.IsRoot r → times r ([], x.2) = 1 := by
  classical
  have e := once_roots f0 hf hd greatest
  have nd : g.roots.Nodup := e ▸ Multiset.nodup_dedup _
  refine ⟨doubling_ends g, fun k hc hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := search_finds nd hε (around_proper k) hc
  rw [hk] at h1 h2 h3
  refine ⟨h1, h2, fun x hx no => ?_⟩
  obtain ⟨a, c, t⟩ := h3 x hx no
  refine ⟨a, c, fun r hr => ?_⟩
  have hr' : r ∈ g.roots := by rw [e, Multiset.mem_dedup]; exact (mem_roots f0).2 hr
  exact t r hr' (all_inside hk r hr')

end Distinctions.Finding
