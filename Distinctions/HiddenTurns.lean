import Distinctions.LeftBehind

/-!
# What a joined graph hides

A graph of `×` nodes, every link between two of them given. A `×` with both sides in its own names holds one of two sides, so the number for the graph is a sum over one side per node of the product of its links (`number`). A probe at some
open ports sees one entry for each pattern of sides there (`seen`).

* **An open loop makes the number 0** (`open_loop`). A link of the four ways (`way`) says whether the sides at its ends agree or differ (`way_says`). If a loop has an odd number of links where they differ, no choice of sides is left.
  This holds for any graph. A graph that is not 0 has two sides to which all those links keep (`two_sides`).
* **Where a turn sits cannot be seen** (`hidden`). Let some links of that sort join all the nodes. Every other link may be anything that keeps opposites, a turn of any size too. Then any set of open ports sees two patterns, each the flip of
  the other, and two entries of equal size. So the whole graph shows one number and one sign, like a single node.
* **For eighths of a turn not even the number depends on where they are** (`hidden_eighths`): with `n` of them its square is `(1/2)ⁿ`, or the graph is 0.

So two eighths in such a graph do not affect each other, at any distance. What can be seen is a whole line of turns that cuts the graph in two, which the second point leaves out (`tools/join-grid/HiddenTurns.py` has that case).

**Assumed:** the number of a graph is this sum, which is the rule for joins that have all closed as "same", and ports hold real numbers.
-/

namespace Distinctions.HiddenTurns

open Finset Distinctions.LeftBehind

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype P]

/-- What a link gives for the side at each of its ends. -/
abbrev Link := ZMod 2 → ZMod 2 → ℝ

/-- The product of all links, for one choice of sides. -/
def term (src tgt : E → V) (M : E → Link) (s : V → ZMod 2) : ℝ := ∏ e, M e (s (src e)) (s (tgt e))

/-- The number for the whole graph. -/
def number (src tgt : E → V) (M : E → Link) : ℝ := ∑ s : V → ZMod 2, term src tgt M s

/-- What a probe at the open ports sees, for the pattern `x` of sides there. Port `p` is at node `g p`. -/
def seen (src tgt : E → V) (M : E → Link) (g : P → V) (x : P → ZMod 2) : ℝ := ∑ s : V → ZMod 2, if (fun p => s (g p)) = x then term src tgt M s else 0

/-- The link says whether the sides at its ends agree (`0`) or differ (`1`). -/
def Says (m : Link) (c : ZMod 2) : Prop := ∀ x y, m x y ≠ 0 → y = x + c

/-- Flipping both ends changes at most the sign. -/
def KeepsOpposites (m : Link) : Prop := ∀ x y, m (x + 1) (y + 1) ^ 2 = m x y ^ 2

theorem both {Q : ZMod 2 → Prop} (a : Q 0) (b : Q 1) (x : ZMod 2) : Q x := by
  have : x = 0 ∨ x = 1 := by revert x; decide
  rcases this with rfl | rfl <;> assumption

theorem says_agree {m : Link} (a : m 0 1 = 0) (b : m 1 0 = 0) : Says m 0 :=
  both (both (fun _ => by decide) (fun h => absurd a h)) (both (fun h => absurd b h) (fun _ => by decide))

theorem says_differ {m : Link} (a : m 0 0 = 0) (b : m 1 1 = 0) : Says m 1 :=
  both (both (fun h => absurd a h) (fun _ => by decide)) (both (fun _ => by decide) (fun h => absurd b h))

theorem keeps_of {m : Link} (a : m 1 1 ^ 2 = m 0 0 ^ 2) (b : m 1 0 ^ 2 = m 0 1 ^ 2) : KeepsOpposites m :=
  both (both a b) (both b.symm a.symm)

theorem way_says (p : Kind) : Says (way p) p.2 :=
  kinds (fun p => Says (way p) p.2) (says_agree rfl rfl) (says_differ rfl rfl) (says_agree rfl rfl) (says_differ rfl rfl) p

theorem way_keeps (p : Kind) : KeepsOpposites (way p) := by
  refine kinds (fun p => KeepsOpposites (way p)) ?_ ?_ ?_ ?_ p
  · exact keeps_of (show (1 : ℝ) ^ 2 = 1 ^ 2 from rfl) (show (0 : ℝ) ^ 2 = 0 ^ 2 from rfl)
  · exact keeps_of (show (0 : ℝ) ^ 2 = 0 ^ 2 from rfl) (show (1 : ℝ) ^ 2 = 1 ^ 2 from rfl)
  · exact keeps_of (show (-1 : ℝ) ^ 2 = 1 ^ 2 by norm_num) (show (0 : ℝ) ^ 2 = 0 ^ 2 from rfl)
  · exact keeps_of (show (0 : ℝ) ^ 2 = 0 ^ 2 from rfl) (show (-1 : ℝ) ^ 2 = 1 ^ 2 by norm_num)

/-- A turn by any angle. -/
noncomputable def turned (t : ℝ) : Link := !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem turned_keeps (t : ℝ) : KeepsOpposites (turned t) :=
  keeps_of rfl (show Real.sin t ^ 2 = (-Real.sin t) ^ 2 by ring)

theorem eighth_size (x y : ZMod 2) : turned (Real.pi / 4) x y ^ 2 = 1 / 2 := by
  have h : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have c : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by rw [Real.cos_pi_div_four, h]
  have d : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by rw [Real.sin_pi_div_four, h]
  exact both (Q := fun x => ∀ y, turned (Real.pi / 4) x y ^ 2 = 1 / 2) (both c ((neg_sq _).trans d)) (both d c) x y

variable {src tgt : E → V} {M : E → Link}

omit [Fintype V] [DecidableEq V] in
theorem says_term {c : ZMod 2} {e : E} (h : Says (M e) c) {s : V → ZMod 2} (hs : term src tgt M s ≠ 0) : s (tgt e) = s (src e) + c :=
  h _ _ (prod_ne_zero_iff.mp hs e (mem_univ e))

/-- **A graph whose number is not 0 has two sides**, and every link that says something keeps to them. -/
theorem two_sides (h : number src tgt M ≠ 0) : ∃ s : V → ZMod 2, ∀ e c, Says (M e) c → s (tgt e) = s (src e) + c := by
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, fun e c hc => says_term hc hs⟩

/-- **An open loop makes the number 0.** The loop visits `v 0, v 1, …, v n = v 0` along the links `w i`, each taken in either direction. -/
theorem open_loop {n : ℕ} (v : ℕ → V) (w : ℕ → E) (c : ℕ → ZMod 2) (step : ∀ i < n, (src (w i) = v i ∧ tgt (w i) = v (i + 1)) ∨ (src (w i) = v (i + 1) ∧ tgt (w i) = v i))
    (told : ∀ i < n, Says (M (w i)) (c i)) (back : v n = v 0) (odd : ∑ i ∈ range n, c i = 1) : number src tgt M = 0 := by
  by_contra h
  obtain ⟨s, hs⟩ := two_sides h
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have go : ∀ k ≤ n, s (v k) = s (v 0) + ∑ i ∈ range k, c i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have a := hs _ _ (told k hk); rw [sum_range_succ, ← add_assoc, ← ih (by omega)]
      rcases step k hk with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at a
      · exact a
      · rw [a, add_assoc, two, add_zero]
  have := go n le_rfl; rw [back, odd] at this
  exact one_ne_zero (left_eq_add.mp this)

omit [Fintype V] [DecidableEq V] in
theorem term_flip (k : ∀ e, KeepsOpposites (M e)) (s : V → ZMod 2) : term src tgt M (s + 1) ^ 2 = term src tgt M s ^ 2 := by
  simp only [term, ← prod_pow]; exact prod_congr rfl fun e _ => k e _ _

/-- The links that say something join all the nodes. -/
def Joins (src tgt : E → V) (M : E → Link) : Prop := ∀ u v, Relation.EqvGen (fun u v => ∃ e c, Says (M e) c ∧ src e = u ∧ tgt e = v) u v

omit [Fintype V] [DecidableEq V] in
theorem only_two (j : Joins src tgt M) {s r : V → ZMod 2} (hs : term src tgt M s ≠ 0) (hr : term src tgt M r ≠ 0) : r = s ∨ r = s + 1 := by
  have same : ∀ u v, r u - s u = r v - s v := fun u v => by
    induction j u v with
    | rel u v h => obtain ⟨e, c, h, rfl, rfl⟩ := h; rw [says_term h hs, says_term h hr]; ring
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases isEmpty_or_nonempty V with _ | ⟨⟨u⟩⟩
  · exact Or.inl (Subsingleton.elim _ _)
  · rcases two (r u - s u) with h | h
    · left; funext v; exact sub_eq_zero.mp ((same v u).trans h)
    · right; funext v; have := (same v u).trans h; simpa [add_comm] using sub_eq_iff_eq_add.mp this

theorem flip_ne {A : Type*} [Nonempty A] (x : A → ZMod 2) : x ≠ x + 1 := fun h => by
  obtain ⟨a⟩ := ‹Nonempty A›; exact one_ne_zero (left_eq_add.mp (congrFun h a))

theorem seen_eq (j : Joins src tgt M) [Nonempty P] (g : P → V) {s : V → ZMod 2} (hs : term src tgt M s ≠ 0) (x : P → ZMod 2) :
    seen src tgt M g x = if x = (fun p => s (g p)) then term src tgt M s else if x = (fun p => s (g p)) + 1 then term src tgt M (s + 1) else 0 := by
  have : Nonempty V := ‹Nonempty P›.map g
  have z : ∀ r ∈ univ, r ∉ ({s, s + 1} : Finset (V → ZMod 2)) → (if (fun p => r (g p)) = x then term src tgt M r else 0) = 0 := by
    intro r _ hr; simp only [mem_insert, mem_singleton, not_or] at hr
    split_ifs
    · by_contra h; exact (only_two j hs h).elim hr.1 hr.2
    · rfl
  rw [seen, ← sum_subset (subset_univ _) (fun r hr hn => z r hr hn), sum_pair (flip_ne s)]
  have e : (fun p => (s + 1) (g p)) = (fun p => s (g p)) + 1 := rfl
  rw [e]
  by_cases a : x = fun p => s (g p)
  · subst a; simp [(flip_ne fun p => s (g p)).symm]
  · by_cases b : x = (fun p => s (g p)) + 1
    · subst b; simp [flip_ne fun p => s (g p), (flip_ne fun p => s (g p)).symm]
    · simp [a, b, Ne.symm a, Ne.symm b]

/-- **Where a turn sits cannot be seen.** If links that say something join all the nodes, and the others keep opposites, any open ports see one pattern and its flip, with entries of equal size. -/
theorem hidden (j : Joins src tgt M) (k : ∀ e, KeepsOpposites (M e)) [Nonempty P] (g : P → V) :
    ∃ (x₀ : P → ZMod 2) (a b : ℝ), (b = a ∨ b = -a) ∧ ∀ x, seen src tgt M g x = if x = x₀ then a else if x = x₀ + 1 then b else 0 := by
  by_cases h : ∃ s, term src tgt M s ≠ 0
  · obtain ⟨s, hs⟩ := h
    exact ⟨_, _, _, sq_eq_sq_iff_eq_or_eq_neg.mp (term_flip k s), seen_eq j g hs⟩
  · push Not at h
    exact ⟨0, 0, 0, Or.inl rfl, fun x => by simp [seen, h]⟩

theorem way_size_one {p : Kind} {x y : ZMod 2} (h : way p x y ≠ 0) : way p x y ^ 2 = 1 := by
  have o : ∀ r : ℝ, r = 0 ∨ r = 1 ∨ r = -1 → r ≠ 0 → r ^ 2 = 1 := by rintro r (rfl | rfl | rfl) <;> norm_num
  have n : ∀ p x y, way p x y = 0 ∨ way p x y = 1 ∨ way p x y = -1 := by
    intro p x y; refine kinds (fun p => way p x y = 0 ∨ way p x y = 1 ∨ way p x y = -1) ?_ ?_ ?_ ?_ p <;> fin_cases x <;> fin_cases y <;> simp [way]
  exact o _ (n p x y) h

/-- **For eighths the number does not depend on where they are.** The links in `T` turn by an eighth, all others are of the four ways and join the nodes. What the open ports see has the square `(1/2)ⁿ`, with `n` the size of `T`, or is 0. -/
theorem hidden_eighths (j : Joins src tgt M) (T : Finset E) (eighth : ∀ e ∈ T, M e = turned (Real.pi / 4)) (rest : ∀ e ∉ T, ∃ p, M e = way p) [Nonempty P] (g : P → V) :
    ∃ (x₀ : P → ZMod 2) (a b : ℝ), (a ^ 2 = 0 ∨ a ^ 2 = (1 / 2) ^ T.card) ∧ (b = a ∨ b = -a) ∧ ∀ x, seen src tgt M g x = if x = x₀ then a else if x = x₀ + 1 then b else 0 := by
  classical
  have k : ∀ e, KeepsOpposites (M e) := fun e => by
    by_cases h : e ∈ T
    · rw [eighth e h]; exact turned_keeps _
    · obtain ⟨p, hp⟩ := rest e h; rw [hp]; exact way_keeps p
  by_cases h : ∃ s, term src tgt M s ≠ 0
  · obtain ⟨s, hs⟩ := h
    refine ⟨_, _, _, Or.inr ?_, sq_eq_sq_iff_eq_or_eq_neg.mp (term_flip k s), seen_eq j g hs⟩
    have each : ∀ e, M e (s (src e)) (s (tgt e)) ^ 2 = if e ∈ T then 1 / 2 else 1 := fun e => by
      have ne := prod_ne_zero_iff.mp hs e (mem_univ e)
      split_ifs with he
      · rw [eighth e he]; exact eighth_size _ _
      · obtain ⟨p, hp⟩ := rest e he; rw [hp] at ne ⊢; exact way_size_one ne
    rw [term, ← prod_pow, prod_congr rfl fun e _ => each e, prod_ite]; simp
  · push Not at h
    exact ⟨0, 0, 0, Or.inl (by simp), Or.inl rfl, fun x => by simp [seen, h]⟩

end Distinctions.HiddenTurns
