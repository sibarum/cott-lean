import Distinctions.ClosedLoops

/-!
# How often two ports join in each of the four ways

`ClosedLoops.lean` lists four ways to join two ports: the same value, the opposite one, and the mirrors of these. Their squares add up as odds do. Here they *are* the odds, for two ports that are not
connected yet.

**The four ways are a question we have already** (`same_way`, `mirror_way`, `crossed_way`, `opposite_way`). Put the two ports into the step of a filter, the light and the record, and ask the record for `1/0` or `0` and the light for `1` or
`−1`. The step is a graph without loops (`Record.step_graph`), and it closes none here (`with_record`, `with_light`).

**Their odds are forced** (`ways_forced`). Take the near ports of two shared ports, with far ends `v` and `x`. Assume that either far end can be asked first and then acts as a port that holds what it gave, and that what is left can be asked in
the sense of `Asked`. Then each way occurs a quarter of the time (`quarter`), and with `v` and `x` given it occurs as often as its share of the squares.

**The two far ends are then related, though they never met** (`never_met`). Each way leaves them joined by its own link. This is entanglement swapping, for real numbers.

**That the far ends stay as they were is not enough** (`far_not_enough`). It leaves open how often the two turns occur and how often the two mirrors. What settles it is that the second question can be chosen freely after the first
answer.

What is new among the assumptions is that this step can be asked with a record that is in use. For one that is not in use that is the `×` of `Record.lean`. The squared rule meets it all (`met`).

For ports that are connected already, where joining closes a loop, see `ClosingOdds.lean`.
-/

namespace Distinctions.FourWays

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Record Distinctions.Askable

/-! ## The question -/

theorem same_way (v x : Fin 2 → ℝ) : meeting v x ![1, 1] ![1, 0] = v 0 * x 0 + v 1 * x 1 := by simp [meeting_eq]
theorem mirror_way (v x : Fin 2 → ℝ) : meeting v x ![-1, 1] ![1, 0] = v 1 * x 1 - v 0 * x 0 := by simp [meeting_eq]; ring
theorem crossed_way (v x : Fin 2 → ℝ) : meeting v x ![1, 1] ![0, 1] = v 0 * x 1 + v 1 * x 0 := by simp [meeting_eq]
theorem opposite_way (v x : Fin 2 → ℝ) : meeting v x ![-1, 1] ![0, 1] = v 1 * x 0 - v 0 * x 1 := by simp [meeting_eq]; ring

/-- The numbers of the step when the record holds `x`, with `v` at the far end. -/
def byRecord (x : Fin 2 → ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k => meeting (![![1, 0], ![0, 1]] k) x (![![1, 0], ![0, 1]] j) (![![1, 0], ![0, 1]] i)

/-- The same when the light holds `v`, with `x` at the far end. -/
def byLight (v : Fin 2 → ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k => meeting v (![![1, 0], ![0, 1]] k) (![![1, 0], ![0, 1]] j) (![![1, 0], ![0, 1]] i)

theorem byRecord_rd (x y z v : Fin 2 → ℝ) : rd (byRecord x) y z v = meeting v x z y := by simp [rd_eq, byRecord, meeting_eq]; ring
theorem byLight_rd (v y z x : Fin 2 → ℝ) : rd (byLight v) y z x = meeting v x z y := by simp [rd_eq, byLight, meeting_eq]; ring

theorem byRecord_all (x v : Fin 2 → ℝ) : all (byRecord x) v = (x 0 ^ 2 + x 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [all, Askable.row, byRecord_rd, meeting_eq]; ring
theorem byLight_all (v x : Fin 2 → ℝ) : all (byLight v) x = (v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [all, Askable.row, byLight_rd, meeting_eq]; ring

/-- A port that is given a value reads as with that value. -/
theorem fed_any {ι : Type} (S : Tree ℝ (Option ι)) {w : Fin 2 → ℝ} (hw : w ≠ 0) (x : ι → Fin 2 → ℝ) : (feed S (.holds w hw)).fits x ↔ S.fits (at_ w x) := by
  rw [feed_fits]
  constructor
  · rintro ⟨u, u0, hS, e⟩
    obtain ⟨l, hl, rfl⟩ := same_smul hw u0 e
    exact (tree_scale S hl w _).1 hS
  · exact fun h => ⟨w, hw, h, show w 0 * w 1 - w 1 * w 0 = 0 by ring⟩

/-- The ports of the step, with the record's first. -/
def recordFirst : Option Unit ⊕ Option Unit ≃ Option Three where
  toFun o := o.elim (fun p => p.elim (some (some (some ()))) fun _ => some (some none)) fun p => p.elim none fun _ => some none
  invFun o := o.elim (.inr none) fun p => p.elim (.inr (some ())) fun q => q.elim (.inl (some ())) fun _ => .inl none
  left_inv o := by rcases o with (_ | _) | (_ | _) <;> rfl
  right_inv o := by rcases o with _ | _ | _ | _ <;> rfl

/-- The same with the light's first. -/
def lightFirst : Option Unit ⊕ Option Unit ≃ Option Three where
  toFun o := o.elim (fun p => p.elim none fun _ => some (some none)) fun p => p.elim (some (some (some ()))) fun _ => some none
  invFun o := o.elim (.inl none) fun p => p.elim (.inr (some ())) fun q => q.elim (.inl (some ())) fun _ => .inr none
  left_inv o := by rcases o with (_ | _) | (_ | _) <;> rfl
  right_inv o := by rcases o with _ | _ | _ | _ <;> rfl

/-- **With one far end given, what is left is a graph without loops.** -/
theorem with_record {x : Fin 2 → ℝ} (hx : x ≠ 0) : ∃ G : Tree ℝ Three, Says G (byRecord x) := by
  obtain ⟨T, hT⟩ := step_graph
  refine ⟨feed (.name recordFirst T) (.holds x hx), says_of_values fun y z v hy _ _ => ?_⟩
  have e : at_ x (at_ y (at_ z fun _ => v)) ∘ recordFirst = Sum.elim (at_ v fun _ => z) (at_ x fun _ => y) := by
    funext o; rcases o with (_ | _) | (_ | _) <;> rfl
  rw [left, fed_any, byRecord_rd, ← hT v x z y hx hy, ← e]; rfl

theorem with_light {v : Fin 2 → ℝ} (hv : v ≠ 0) : ∃ G : Tree ℝ Three, Says G (byLight v) := by
  obtain ⟨T, hT⟩ := step_graph
  refine ⟨feed (.name lightFirst T) (.holds v hv), says_of_values fun y z x hy _ hx => ?_⟩
  have e : at_ v (at_ y (at_ z fun _ => x)) ∘ lightFirst = Sum.elim (at_ v fun _ => z) (at_ x fun _ => y) := by
    funext o; rcases o with (_ | _) | (_ | _) <;> rfl
  rw [left, fed_any, byLight_rd, ← hT v x z y hx hy, ← e]; rfl

/-! ## Its odds -/

/-- `F y z v x` is how often the record gives `y`, the light `z`, and the two far ends `v` and `x`. **Either far end can be asked first**, and then acts as a port that holds what it gave. -/
structure JoinAsked (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  x_first : ∀ x, x ≠ 0 → ∃ G K J, Says G (byRecord x) ∧ Asked D A G K J ∧ ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → F y z v x = A x * J y z v
  v_first : ∀ v, v ≠ 0 → ∃ G K J, Says G (byLight v) ∧ Asked D A G K J ∧ ∀ y z x, y ≠ 0 → z ≠ 0 → x ≠ 0 → F y z v x = A v * J y z x

/-- Two squares that weigh the same in one way of looking weigh the same in another. -/
theorem alike {a b n p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h₁ : a * (p + q) ^ 2 + b * (q - p) ^ 2 = n * (p ^ 2 + q ^ 2))
    (h₂ : a * (p - q) ^ 2 + b * (-q - p) ^ 2 = n * (p ^ 2 + q ^ 2)) : a = n / 2 ∧ b = n / 2 := by
  have d : a = b := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a - b) * (p * q) = 0)).resolve_right (mul_ne_zero hp hq))
    linear_combination (h₁ - h₂) / 4
  have s : 0 < p ^ 2 + q ^ 2 := by positivity
  have e : a + b = n := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a + b - n) * (p ^ 2 + q ^ 2) = 0)).resolve_right s.ne')
    linear_combination (h₁ + h₂) / 2
  constructor <;> linarith

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)

/-- The four answers. -/
def Way (y z : Fin 2 → ℝ) : Prop := (y = ![1, 0] ∨ y = ![0, 1]) ∧ (z = ![1, 1] ∨ z = ![-1, 1])

theorem Way.ne {y z : Fin 2 → ℝ} (w : Way y z) : y ≠ 0 ∧ z ≠ 0 := by
  obtain ⟨rfl | rfl, rfl | rfl⟩ := w
  · exact ⟨ne_left one_ne_zero, ne_left one_ne_zero⟩
  · exact ⟨ne_left one_ne_zero, ne_right one_ne_zero⟩
  · exact ⟨ne_right one_ne_zero, ne_left one_ne_zero⟩
  · exact ⟨ne_right one_ne_zero, ne_right one_ne_zero⟩

include O H

/-- With a far end that is neither `0`, `1/0`, `1` nor `−1`, the odds are forced at once. -/
theorem forced_at {v : Fin 2 → ℝ} (v0 : v 0 ≠ 0) (v1 : v 1 ≠ 0) (v2 : v 0 ^ 2 - v 1 ^ 2 ≠ 0) {G K J} (hG : Says G (byLight v)) (Q : Asked D A G K J) {y z : Fin 2 → ℝ} (w : Way y z)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) : J y z x * (x 0 ^ 2 + x 1 ^ 2) * (4 * (v 0 ^ 2 + v 1 ^ 2)) = meeting v x z y ^ 2 := by
  have i : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have o : (![0, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have p : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have m : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have p' : (![1, -1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have qv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by positivity
  obtain ⟨n, -, hn⟩ := first_as O H hG Q i
  obtain ⟨n', -, hn'⟩ := first_as O H hG Q o
  have sum : ∀ x : Fin 2 → ℝ, x ≠ 0 → n * Askable.row (byLight v) ![1, 0] x + n' * Askable.row (byLight v) ![0, 1] x = (x 0 ^ 2 + x 1 ^ 2) / 2 := fun x hx => by
    have := Q.one_first _ x i hx
    rw [opp_far, half O hx] at this
    rw [← hn x hx, ← hn' x hx]; linear_combination (x 0 ^ 2 + x 1 ^ 2) * this
  have a := sum _ i
  have b := sum _ o
  simp [Askable.row, byLight_rd, meeting_eq] at a b
  have nn : n = n' := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (n - n') * (v 0 ^ 2 - v 1 ^ 2) = 0)).resolve_right v2)
    linear_combination a - b
  have nv : n * (v 0 ^ 2 + v 1 ^ 2) = 1 / 2 := by rw [← nn] at a; linear_combination a
  -- one answer of the record
  have one : ∀ y : Fin 2 → ℝ, (y = ![1, 0] ∨ y = ![0, 1]) → ∀ l l' : ℝ, (∀ x : Fin 2 → ℝ, x ≠ 0 → J y ![1, 1] x * (x 0 ^ 2 + x 1 ^ 2) = l * rd (byLight v) y ![1, 1] x ^ 2) →
      (∀ x : Fin 2 → ℝ, x ≠ 0 → J y ![-1, 1] x * (x 0 ^ 2 + x 1 ^ 2) = l' * rd (byLight v) y ![-1, 1] x ^ 2) → l = n / 2 ∧ l' = n / 2 := by
    intro y hy l l' h h'
    have y0 : y ≠ 0 := by rcases hy with rfl | rfl <;> assumption
    have K1 : ∀ x : Fin 2 → ℝ, x ≠ 0 → l * rd (byLight v) y ![1, 1] x ^ 2 + l' * rd (byLight v) y ![-1, 1] x ^ 2 = n * Askable.row (byLight v) y x := fun x hx => by
      have := Q.one_second y _ x y0 p hx
      rw [opp_one] at this
      have k : K y x * (x 0 ^ 2 + x 1 ^ 2) = n * Askable.row (byLight v) y x := by
        rcases hy with rfl | rfl
        · exact hn x hx
        · rw [nn]; exact hn' x hx
      rw [← h x hx, ← h' x hx, ← k, ← this]; ring
    have c := K1 _ p
    have d := K1 _ p'
    rcases hy with rfl | rfl
    · simp [Askable.row, byLight_rd, meeting_eq] at c d
      exact alike v0 v1 (by linear_combination c) (by linear_combination d)
    · simp [Askable.row, byLight_rd, meeting_eq] at c d
      exact alike v0 v1 (by linear_combination c) (by linear_combination d)
  obtain ⟨y0, z0⟩ := w.ne
  obtain ⟨hy, hz⟩ := w
  obtain ⟨l, -, hl⟩ := found_as O H hG Q y0 p
  obtain ⟨l', -, hl'⟩ := found_as O H hG Q y0 m
  obtain ⟨e, e'⟩ := one y hy l l' hl hl'
  rcases hz with rfl | rfl
  · rw [hl x hx, e, byLight_rd]; linear_combination 2 * meeting v x ![1, 1] y ^ 2 * nv
  · rw [hl' x hx, e', byLight_rd]; linear_combination 2 * meeting v x ![-1, 1] y ^ 2 * nv

/-- **The odds of the four ways are forced**: the square of what the way reads, as a share. -/
theorem ways_forced {F} (Q : JoinAsked D A F) {y z : Fin 2 → ℝ} (w : Way y z) {v x : Fin 2 → ℝ} (hv : v ≠ 0) (hx : x ≠ 0) :
    F y z v x = meeting v x z y ^ 2 / (8 * ((v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2))) := by
  obtain ⟨y0, z0⟩ := w.ne
  have qv := sq_pos hv
  have qx := sq_pos hx
  -- at two far ends where they are forced at once
  have at_g : ∀ g : Fin 2 → ℝ, g 0 ≠ 0 → g 1 ≠ 0 → g 0 ^ 2 - g 1 ^ 2 ≠ 0 → F y z g x * (8 * ((g 0 ^ 2 + g 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2))) = meeting g x z y ^ 2 := fun g g0 g1 g2 => by
    have hg : g ≠ 0 := fun e => g0 (by rw [e]; rfl)
    obtain ⟨G, K, J, hG, q, hF⟩ := Q.v_first g hg
    rw [hF y z x y0 z0 hx, half O hg, ← forced_at O H g0 g1 g2 hG q w hx]; ring
  obtain ⟨G, K, J, hG, q, hF⟩ := Q.x_first x hx
  obtain ⟨l, -, hl⟩ := found_as O H hG q y0 z0
  obtain ⟨g, g0, g1, g2, gm⟩ : ∃ g : Fin 2 → ℝ, g 0 ≠ 0 ∧ g 1 ≠ 0 ∧ g 0 ^ 2 - g 1 ^ 2 ≠ 0 ∧ meeting g x z y ≠ 0 := by
    by_contra h
    push Not at h
    have a := h ![2, 1] (by simp) (by simp) (by norm_num)
    have b := h ![2, -1] (by simp) (by simp) (by norm_num)
    apply hx
    obtain ⟨rfl | rfl, rfl | rfl⟩ := w <;> simp [meeting_eq] at a b <;> ext i <;> fin_cases i <;> simp <;> linarith
  have hg : g ≠ 0 := fun e => g0 (by rw [e]; rfl)
  have qg := sq_pos hg
  have L : l * (4 * (x 0 ^ 2 + x 1 ^ 2)) = 1 := by
    have a := at_g g g0 g1 g2
    have b := hl g hg
    rw [hF y z g y0 z0 hg, half O hx] at a
    rw [byRecord_rd] at b
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (l * (4 * (x 0 ^ 2 + x 1 ^ 2)) - 1) * meeting g x z y ^ 2 = 0)).resolve_right (pow_ne_zero 2 gm))
    linear_combination a - 4 * (x 0 ^ 2 + x 1 ^ 2) * b
  have b := hl v hv
  rw [byRecord_rd] at b
  rw [hF y z v y0 z0 hv, half O hx, eq_div_iff (by positivity)]
  linear_combination 4 * (x 0 ^ 2 + x 1 ^ 2) * b + meeting v x z y ^ 2 * L

/-- **Each way occurs a quarter of the time**, over everything the far ends can give. -/
theorem quarter {F} (Q : JoinAsked D A F) {y z : Fin 2 → ℝ} (w : Way y z) {v x : Fin 2 → ℝ} (hv : v ≠ 0) (hx : x ≠ 0) :
    F y z v x + F y z (opp v) x + (F y z v (opp x) + F y z (opp v) (opp x)) = 1 / 4 := by
  have ov := Polarizers.opp_ne hv
  have ox := Polarizers.opp_ne hx
  have qv := (sq_pos hv).ne'
  have qx := (sq_pos hx).ne'
  rw [ways_forced O H Q w hv hx, ways_forced O H Q w ov hx, ways_forced O H Q w hv ox, ways_forced O H Q w ov ox, sq_opp, sq_opp, ← add_div, ← add_div, ← add_div, div_eq_div_iff (by positivity) (by norm_num)]
  obtain ⟨rfl | rfl, rfl | rfl⟩ := w <;> simp [meeting_eq, opp] <;> ring

/-- **The far ends are related, though they never met.** Joined the opposite way, they never give the same value. Joined the same way, they never give opposite ones. -/
theorem never_met {F} (Q : JoinAsked D A F) {v : Fin 2 → ℝ} (hv : v ≠ 0) : F ![0, 1] ![-1, 1] v v = 0 ∧ F ![1, 0] ![1, 1] v (opp v) = 0 := by
  constructor
  · rw [ways_forced O H Q ⟨.inr rfl, .inr rfl⟩ hv hv, opposite_way]; simp; left; ring
  · rw [ways_forced O H Q ⟨.inl rfl, .inl rfl⟩ hv (Polarizers.opp_ne hv), same_way]; simp [opp]; left; ring

/-- **Such odds exist.** The squares meet every assumption. -/
theorem met : ∃ F, JoinAsked D A F := by
  refine ⟨fun y z v x => meeting v x z y ^ 2 / (4 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * ((v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)))), fun x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨G, hG⟩ := with_record hx
    refine ⟨G, _, _, hG, asked_squares O H hG (sq_pos hx) (byRecord_all x), fun y z v hy hz hv => ?_⟩
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    have c := (sq_pos hv).ne'
    have d := (sq_pos hx).ne'
    rw [half O hx, byRecord_rd]; field_simp; norm_num
  · obtain ⟨G, hG⟩ := with_light hv
    refine ⟨G, _, _, hG, asked_squares O H hG (sq_pos hv) (byLight_all v), fun y z x hy hz hx => ?_⟩
    have a := (sq_pos hy).ne'
    have b := (sq_pos hz).ne'
    have c := (sq_pos hv).ne'
    have d := (sq_pos hx).ne'
    rw [half O hv, byLight_rd]; field_simp; norm_num
end

/-- **Undisturbed far ends do not settle it.** Give the two turns the weight `a` each and the two mirrors `1/2 − a`. For every `a` the far ends stay as they were. -/
theorem far_not_enough (a : ℝ) (v x : Fin 2 → ℝ) : a * meeting v x ![1, 1] ![1, 0] ^ 2 + a * meeting v x ![-1, 1] ![0, 1] ^ 2 +
    ((1 / 2 - a) * meeting v x ![-1, 1] ![1, 0] ^ 2 + (1 / 2 - a) * meeting v x ![1, 1] ![0, 1] ^ 2) = 1 / 2 * ((v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [same_way, mirror_way, crossed_way, opposite_way]; ring

end Distinctions.FourWays
