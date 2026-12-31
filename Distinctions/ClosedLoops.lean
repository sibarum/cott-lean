import Distinctions.Askable

/-!
# What happens when a join closes a loop

`Askable.lean` lets graphs grow without loops. Here two graphs, each with a far port and two near ones, are joined at both near ports. That closes a loop and leaves two ports open. A closed loop is
read by the rule of `Joining.lean`: it counts as nothing when it returns after two rounds and not one.

* **A closed loop with two open ports says what a single link says** (`closed_is_link`), unless it settles a value.
* **A link can be asked exactly when it keeps opposites** (`link_iff`). So the condition on a loop is not on what is inside it but on what it amounts to from outside.
* **That all links inside agree on opposites is not enough** (`turned_iff`). Join two `×` with a turn in each of the two links. Every link keeps opposites. The result does so only if one of the turns is none at all or
  a quarter. With an eighth in both, the far end is settled, whatever the near end gives (`eighths_settle`).
* **Closing can only lose** (`only_less`): the squares left are at most those of the two graphs multiplied. Two plain `×` lose nothing. One turn in the loop leaves `cos²` of it (`one_turn`).
* **There are four ways to join two ports, and together they lose nothing** (`four_ways`): the same value, the opposite one, and the mirrors of these two.

Read as "some values fit", the loop of two plain `×` says nothing at all (`fits_nothing`).

Not shown: that the shares in `four_ways` are how often a loop closes in each way (`FourWays.lean` has it for ports that are not connected yet), and anything about ports that hold `i`.
-/

namespace Distinctions.ClosedLoops

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Record Distinctions.Askable

abbrev Numbers := Fin 2 → Fin 2 → Fin 2 → ℝ

/-- What is left at the two near ports when the far one holds `v`. -/
def sheet (t : Numbers) (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => t i j 0 * v 0 + t i j 1 * v 1

/-- The two graphs joined at both near ports, with `v` and `x` in the ports that stay open. -/
noncomputable def closed (t s : Numbers) (v x : Fin 2 → ℝ) : ℝ := added (sheet t v) (sheet s x)

/-- **It reads `0` exactly when the loop returns after two rounds and not one.** -/
theorem closed_rounds (t s : Numbers) (v x : Fin 2 → ℝ) : closed t s v x = 0 ↔ TwoRounds (loop (sheet t v) (sheet s x)) := loop_iff two_ne_zero _ _

/-- What a link reads. -/
def at2 (C : Matrix (Fin 2) (Fin 2) ℝ) (x v : Fin 2 → ℝ) : ℝ := x 0 * (C 0 0 * v 0 + C 0 1 * v 1) + x 1 * (C 1 0 * v 0 + C 1 1 * v 1)

/-- What the closed loop amounts to from outside. -/
noncomputable def outside (t s : Numbers) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => closed t s (Pi.single j 1) (Pi.single i 1)

theorem closed_eq (t s : Numbers) (v x : Fin 2 → ℝ) : closed t s v x = at2 (outside t s) x v := by
  simp [closed, outside, at2, added, sheet, Ports.equal, Fin.sum_univ_two]; ring

/-- The two-port graph `S` holds exactly where `C` reads `0`. The near port comes first. -/
def Link (S : Tree ℝ (Option Unit)) (C : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∀ x v, x ≠ 0 → v ≠ 0 → (S.fits (at_ x fun _ => v) ↔ at2 C x v = 0)

theorem link_exists {C : Matrix (Fin 2) (Fin 2) ℝ} (d : C.det ≠ 0) : ∃ S, Link S C := by
  obtain ⟨S, hS⟩ := rename (M := !![C 0 1, C 1 1; -C 0 0, -C 1 0]) (by
    rw [Matrix.det_fin_two] at d ⊢; intro e; apply d; simp at e; linear_combination e) _ Histories.wire
  refine ⟨S, fun x v hx _ => ?_⟩
  rw [hS x _ hx, Histories.wire_fits]
  simp [Same, at2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> intro h <;> linear_combination h

/-- **A closed loop with two open ports says what one link says**, and that is a graph without loops. -/
theorem closed_is_link (t s : Numbers) (d : (outside t s).det ≠ 0) :
    ∃ S : Tree ℝ (Option Unit), ∀ x v, x ≠ 0 → v ≠ 0 → (S.fits (at_ x fun _ => v) ↔ TwoRounds (loop (sheet t v) (sheet s x))) := by
  obtain ⟨S, hS⟩ := link_exists d
  exact ⟨S, fun x v hx hv => by rw [hS x v hx hv, ← closed_eq, closed_rounds]⟩

/-! ## Which links can be asked -/

/-- Ask at the near port of a link. `J x v` is how often it gives `x` and the far end `v`. -/
structure LinkAsked (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) (S : Tree ℝ (Option Unit)) (J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  /-- The near port gives a value or its opposite, and the far end stays as it was. -/
  one : ∀ x v, x ≠ 0 → v ≠ 0 → J x v + J (opp x) v = A v
  /-- What the graph settles never occurs. -/
  never : ∀ x v, x ≠ 0 → v ≠ 0 → S.fits (at_ x fun _ => v) → J x v = 0
  /-- A value found acts as a port that holds it. -/
  found : ∀ x (hx : x ≠ 0), (∃ u, u ≠ 0 ∧ ¬ S.fits (at_ x fun _ => u)) → ∃ l, 0 ≤ l ∧ ∀ v, v ≠ 0 → J x v = l * D (feed S (.holds x hx)).says v

/-- Up to one size the squares are kept. -/
def Even (C : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∃ k : ℝ, 0 < k ∧ ∀ v, at2 C ![1, 0] v ^ 2 + at2 C ![0, 1] v ^ 2 = k * (v 0 ^ 2 + v 1 ^ 2)

/-- **That is the same as keeping opposites.** -/
theorem even_iff (C : Matrix (Fin 2) (Fin 2) ℝ) : Even C ↔ Keeps C := by
  rw [keeps_iff]
  constructor
  · rintro ⟨k, k0, h⟩
    have a := h ![1, 0]
    have b := h ![0, 1]
    have c := h ![1, 1]
    simp [at2] at a b c
    refine ⟨k, k0.ne', ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a
    · linear_combination (c - a - b) / 2
    · linear_combination (c - a - b) / 2
    · linear_combination b
  · rintro ⟨z, z0, h⟩
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 0) 1
    have c := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
    refine ⟨z, lt_of_le_of_ne (by rw [← a]; nlinarith [sq_nonneg (C 0 0), sq_nonneg (C 1 0)]) z0.symm, fun v => ?_⟩
    simp [at2]
    linear_combination v 0 ^ 2 * a + 2 * v 0 * v 1 * b + v 1 ^ 2 * c

theorem fed (S : Tree ℝ (Option Unit)) {x : Fin 2 → ℝ} (hx : x ≠ 0) (v : Fin 2 → ℝ) : (feed S (.holds x hx)).says v ↔ S.fits (at_ x fun _ => v) := by
  rw [Tree.says, feed_fits]
  constructor
  · rintro ⟨u, u0, hS, e⟩
    obtain ⟨l, hl, rfl⟩ := same_smul hx u0 e
    exact (tree_scale S hl x _).1 hS
  · exact fun h => ⟨x, hx, h, show x 0 * x 1 - x 1 * x 0 = 0 by ring⟩

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

theorem link_odds {S : Tree ℝ (Option Unit)} {C} (hS : Link S C) {x : Fin 2 → ℝ} (hx : x ≠ 0) (n : at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2 ≠ 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D (feed S (.holds x hx)).says v = at2 C x v ^ 2 / ((at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
  have w0 : (![at2 C x ![0, 1], -at2 C x ![1, 0]] : Fin 2 → ℝ) ≠ 0 := fun e => n (by
    have a := congrFun e 0
    have b := congrFun e 1
    simp at a b
    rw [a, b]; ring)
  have far : ∀ v, at2 C x v = v 0 * at2 C x ![1, 0] + v 1 * at2 C x ![0, 1] := fun v => by simp [at2]; ring
  have zero : S.fits (at_ x fun _ => 0) := by
    obtain ⟨T, hT⟩ := tree_table S
    exact (hT _).2 (T.map_coord_zero (some ()) rfl)
  rw [squared_rule_of_chains O H w0 (fun v => by
    rw [fed]
    by_cases h : v = 0
    · subst h; simp [zero, Same]
    · rw [hS x v hx h, far, Same]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linear_combination h) hv, far v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> ring

/-- **A link can be asked exactly when it keeps opposites.** -/
theorem link_iff {S : Tree ℝ (Option Unit)} {C} (hS : Link S C) : (∃ J, LinkAsked D A S J) ↔ Keeps C := by
  rw [← even_iff]
  have far : ∀ x v, at2 C x v = v 0 * at2 C x ![1, 0] + v 1 * at2 C x ![0, 1] := fun x v => by simp [at2]; ring
  have none : ∀ x, at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2 = 0 → ∀ v, at2 C x v = 0 := fun x n v => by
    have h := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 n
    rw [far, pow_eq_zero_iff two_ne_zero |>.1 h.1, pow_eq_zero_iff two_ne_zero |>.1 h.2]; ring
  constructor
  · rintro ⟨J, Q⟩
    have as : ∀ x, x ≠ 0 → ∃ l : ℝ, 0 ≤ l ∧ ∀ v, v ≠ 0 → J x v * (v 0 ^ 2 + v 1 ^ 2) = l * at2 C x v ^ 2 := fun x hx => by
      by_cases n : at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2 = 0
      · exact ⟨0, le_rfl, fun v hv => by rw [Q.never x v hx hv ((hS x v hx hv).2 (none x n v))]; ring⟩
      · have ex : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ ¬ S.fits (at_ x fun _ => u) := by
          by_contra h
          push Not at h
          have a := (hS x _ hx (ne_left one_ne_zero)).1 (h ![1, 0] (ne_left one_ne_zero))
          have b := (hS x _ hx (ne_right one_ne_zero)).1 (h ![0, 1] (ne_right one_ne_zero))
          exact n (by rw [a, b]; ring)
        obtain ⟨p, p0, hp⟩ := Q.found x hx ex
        refine ⟨p / (at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2), by positivity, fun v hv => ?_⟩
        have := (sq_pos hv).ne'
        rw [hp v hv, link_odds O H hS hx n hv]; field_simp
    obtain ⟨a, a0, ha⟩ := as ![1, 0] (ne_left one_ne_zero)
    obtain ⟨b, b0, hb⟩ := as ![0, 1] (ne_right one_ne_zero)
    obtain ⟨c, -, hc⟩ := as ![1, 1] (ne_left one_ne_zero)
    obtain ⟨d, -, hd⟩ := as ![-1, 1] (ne_right one_ne_zero)
    have e1 : ∀ v, v ≠ 0 → a * at2 C ![1, 0] v ^ 2 + b * at2 C ![0, 1] v ^ 2 = (v 0 ^ 2 + v 1 ^ 2) / 2 := fun v hv => by
      have := Q.one _ v (ne_left one_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0) hv
      rw [opp_far, half O hv] at this
      rw [← ha v hv, ← hb v hv]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * this
    have e2 : ∀ v, v ≠ 0 → c * at2 C ![1, 1] v ^ 2 + d * at2 C ![-1, 1] v ^ 2 = (v 0 ^ 2 + v 1 ^ 2) / 2 := fun v hv => by
      have := Q.one _ v (ne_left one_ne_zero : (![1, 1] : Fin 2 → ℝ) ≠ 0) hv
      rw [opp_one, half O hv] at this
      rw [← hc v hv, ← hd v hv]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * this
    have dt : C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0 := fun z => by
      by_cases w : C 0 0 = 0 ∧ C 0 1 = 0
      · by_cases w' : C 1 0 = 0 ∧ C 1 1 = 0
        · have := e1 ![1, 0] (ne_left one_ne_zero)
          simp [at2, w.1, w'.1] at this
        · have hv : (![-C 1 1, C 1 0] : Fin 2 → ℝ) ≠ 0 := fun h => w' ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
          have := e1 _ hv
          have q := sq_pos hv
          simp [at2, w.1, w.2] at this q
          have r : C 1 0 * C 1 1 = C 1 1 * C 1 0 := mul_comm _ _
          rw [show -(C 1 0 * C 1 1) + C 1 1 * C 1 0 = 0 by ring] at this
          norm_num at this; linarith
      · have hv : (![-C 0 1, C 0 0] : Fin 2 → ℝ) ≠ 0 := fun h => w ⟨by simpa using congrFun h 1, by simpa using congrFun h 0⟩
        have := e1 _ hv
        have q := sq_pos hv
        simp [at2] at this q
        rw [show -(C 0 0 * C 0 1) + C 0 1 * C 0 0 = 0 by ring, show -(C 1 0 * C 0 1) + C 1 1 * C 0 0 = 0 by linear_combination z] at this
        norm_num at this; linarith
    have ab : a = b := by
      have h1 : (![C 1 1, -C 1 0] : Fin 2 → ℝ) ≠ 0 := fun h => dt (by
        have x := congrFun h 0
        have y := congrFun h 1
        simp at x y; rw [x, y]; ring)
      have h2 : (![-C 0 1, C 0 0] : Fin 2 → ℝ) ≠ 0 := fun h => dt (by
        have x := congrFun h 0
        have y := congrFun h 1
        simp at x y; rw [x, y]; ring)
      have x := (e1 _ h1).trans (e2 _ h1).symm
      have y := (e1 _ h2).trans (e2 _ h2).symm
      simp only [at2, Matrix.cons_val_zero, Matrix.cons_val_one] at x y
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (a - b) * (C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2 = 0)).resolve_right (pow_ne_zero 2 dt))
      linear_combination x - y
    have a1 : a ≠ 0 := fun h => by
      have := e1 ![1, 0] (ne_left one_ne_zero)
      rw [← ab, h] at this; norm_num at this
    refine ⟨1 / (2 * a), by positivity, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [at2]
    · have := e1 v hv
      rw [← ab] at this
      field_simp; linear_combination 2 * this
  · rintro ⟨k, k0, hk⟩
    have any : ∀ x v, at2 C x v ^ 2 + at2 C (opp x) v ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * (k * (v 0 ^ 2 + v 1 ^ 2)) := fun x v => by
      rw [← hk]; simp [at2, opp]; ring
    refine ⟨fun x v => at2 C x v ^ 2 / (2 * k * ((x 0 ^ 2 + x 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2))), ?_, ?_, ?_⟩
    · intro x v hx hv
      have a := (sq_pos hx).ne'
      have b := (sq_pos hv).ne'
      rw [sq_opp, ← add_div, any, half O hv]; field_simp
    · intro x v hx hv l
      simp only [(hS x v hx hv).1 l]; simp
    · rintro x hx ⟨u, u0, hu⟩
      have a := sq_pos hx
      have n : at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2 ≠ 0 := fun e => hu ((hS x u hx u0).2 (none x e u))
      refine ⟨(at2 C x ![1, 0] ^ 2 + at2 C x ![0, 1] ^ 2) / (2 * k * (x 0 ^ 2 + x 1 ^ 2)), by positivity, fun v hv => ?_⟩
      have b := (sq_pos hv).ne'
      rw [link_odds O H hS hx n hv]; field_simp
end

/-! ## Two `×` in a loop -/

/-- The numbers of `×`. -/
def times : Numbers := ![![![0, 1], ![0, 0]], ![![0, 0], ![-1, 0]]]

theorem times_says : Says .times times := fun y z v => by
  rw [times_left, rd_eq]; simp [times]; constructor <;> intro h <;> linear_combination h

/-- `×` with a turn in front of each near port. The cosines are `c` and `c'`, the sines `s` and `s'`. -/
def turnedTimes (c s c' s' : ℝ) : Numbers := fun i j k => rd times (![![c, s], ![-s, c]] i) (![![c', s'], ![-s', c']] j) (![![1, 0], ![0, 1]] k)

theorem turned_closed (c s c' s' : ℝ) (v x : Fin 2 → ℝ) : closed times (turnedTimes c s c' s') v x =
    s * s' * (v 0 * x 0 + v 1 * x 1) - c * c' * (v 1 * x 0 + v 0 * x 1) := by
  simp [closed, added, sheet, times, turnedTimes, rd_eq, Ports.equal, Fin.sum_univ_two]; ring

/-- **All links keep opposites, and still the loop need not.** With a turn in each link it does exactly when one of the two products is `0` and the other is not. -/
theorem turned_iff (c s c' s' : ℝ) : Keeps (outside times (turnedTimes c s c' s')) ↔ (c * c' = 0 ∧ s * s' ≠ 0) ∨ (c * c' ≠ 0 ∧ s * s' = 0) := by
  rw [← even_iff]
  have e : ∀ v, at2 (outside times (turnedTimes c s c' s')) ![1, 0] v ^ 2 + at2 (outside times (turnedTimes c s c' s')) ![0, 1] v ^ 2 =
      ((s * s') ^ 2 + (c * c') ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - 4 * (s * s') * (c * c') * (v 0 * v 1) := fun v => by
    rw [← closed_eq, ← closed_eq, turned_closed, turned_closed]; simp; ring
  constructor
  · rintro ⟨k, k0, h⟩
    have a := (e _).symm.trans (h ![1, 0])
    have b := (e _).symm.trans (h ![1, 1])
    simp at a b
    have z : (s * s') * (c * c') = 0 := by linear_combination (2 * a - b) / 4
    rcases mul_eq_zero.1 z with z | z
    · exact .inr ⟨fun w => k0.ne' (by rw [← a, z, w]; ring), z⟩
    · exact .inl ⟨z, fun w => k0.ne' (by rw [← a, z, w]; ring)⟩
  · rintro (⟨z, w⟩ | ⟨w, z⟩)
    · exact ⟨(s * s') ^ 2, by positivity, fun v => by rw [e, z]; ring⟩
    · exact ⟨(c * c') ^ 2, by positivity, fun v => by rw [e, z]; ring⟩

/-- **With a turn in one link only, `cos²` of it is left.** Without a turn nothing is lost. -/
theorem one_turn (c s : ℝ) (v : Fin 2 → ℝ) : at2 (outside times (turnedTimes c s 1 0)) ![1, 0] v ^ 2 + at2 (outside times (turnedTimes c s 1 0)) ![0, 1] v ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← closed_eq, ← closed_eq, turned_closed, turned_closed]; simp; ring

/-- **With the same turn of an eighth in both, the far end is settled**: `1` never occurs there, whatever the near end gives. -/
theorem eighths_settle {c : ℝ} (x : Fin 2 → ℝ) : closed times (turnedTimes c c c c) ![1, 1] x = 0 ∧
    ∀ v, closed times (turnedTimes c c c c) v x = c ^ 2 * (v 0 - v 1) * (x 0 - x 1) := by
  constructor
  · rw [turned_closed]; simp
  · intro v; rw [turned_closed]; ring

/-- **Read as "some values fit", the loop of two `×` says nothing**: `y = 1/0` and `z = 0` fit both, whatever is in the open ports. -/
theorem fits_nothing (v x : Fin 2 → ℝ) : ∃ y z : Fin 2 → ℝ, y ≠ 0 ∧ z ≠ 0 ∧ left (.times : Tree ℝ Three) y z v ∧ left (.times : Tree ℝ Three) y z x :=
  ⟨![1, 0], ![0, 1], ne_left one_ne_zero, ne_right one_ne_zero, by rw [times_left]; simp, by rw [times_left]; simp⟩

/-! ## What closing does to the squares -/

theorem all_sheet (t : Numbers) (v : Fin 2 → ℝ) : all t v = sheet t v 0 0 ^ 2 + sheet t v 0 1 ^ 2 + sheet t v 1 0 ^ 2 + sheet t v 1 1 ^ 2 := by
  simp [all, Askable.row, rd_eq, sheet]; ring

/-- Two directions across from each other, both of size `k`, never catch more of `a` than there is. -/
theorem catch_less {k : ℝ} (k0 : 0 < k) {a₀ a₁ a₂ a₃ f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ : ℝ} (f : f₀ ^ 2 + f₁ ^ 2 + f₂ ^ 2 + f₃ ^ 2 = k) (g : g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2 + g₃ ^ 2 = k)
    (fg : f₀ * g₀ + f₁ * g₁ + f₂ * g₂ + f₃ * g₃ = 0) :
    (a₀ * f₀ + a₁ * f₁ + a₂ * f₂ + a₃ * f₃) ^ 2 + (a₀ * g₀ + a₁ * g₁ + a₂ * g₂ + a₃ * g₃) ^ 2 ≤ k * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  set p := a₀ * f₀ + a₁ * f₁ + a₂ * f₂ + a₃ * f₃ with hp
  set q := a₀ * g₀ + a₁ * g₁ + a₂ * g₂ + a₃ * g₃ with hq
  have e : k * (k * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (p ^ 2 + q ^ 2)) =
      (k * a₀ - p * f₀ - q * g₀) ^ 2 + (k * a₁ - p * f₁ - q * g₁) ^ 2 + (k * a₂ - p * f₂ - q * g₂) ^ 2 + (k * a₃ - p * f₃ - q * g₃) ^ 2 := by
    linear_combination -p ^ 2 * f - q ^ 2 * g - 2 * p * q * fg + 2 * k * p * hp + 2 * k * q * hq
  have : 0 ≤ k * (k * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (p ^ 2 + q ^ 2)) := by rw [e]; positivity
  linarith [(mul_nonneg_iff_of_pos_left k0).1 this]

/-- **Closing a loop can only lose.** What is left is at most the squares of the one graph times the size of the other. -/
theorem only_less (t : Numbers) {s : Numbers} {k : ℝ} (k0 : 0 < k) (hs : ∀ x, all s x = k * (x 0 ^ 2 + x 1 ^ 2)) (v : Fin 2 → ℝ) :
    at2 (outside t s) ![1, 0] v ^ 2 + at2 (outside t s) ![0, 1] v ^ 2 ≤ k * all t v := by
  have a := hs ![1, 0]
  have b := hs ![0, 1]
  have c := hs ![1, 1]
  rw [all_sheet] at a b c
  simp [sheet] at a b c
  have h := catch_less k0 (a₀ := sheet t v 0 0) (a₁ := -sheet t v 0 1) (a₂ := -sheet t v 1 0) (a₃ := sheet t v 1 1)
    (f₀ := s 1 1 0) (f₁ := s 1 0 0) (f₂ := s 0 1 0) (f₃ := s 0 0 0) (g₀ := s 1 1 1) (g₁ := s 1 0 1) (g₂ := s 0 1 1) (g₃ := s 0 0 1)
    (by linear_combination a) (by linear_combination b) (by linear_combination (c - a - b) / 2)
  rw [← closed_eq, ← closed_eq, all_sheet]
  have e : ∀ x : Fin 2 → ℝ, closed t s v x = sheet t v 0 0 * sheet s x 1 1 - sheet t v 0 1 * sheet s x 1 0 - sheet t v 1 0 * sheet s x 0 1 + sheet t v 1 1 * sheet s x 0 0 := fun x => by
    simp [closed, added, Ports.equal, Fin.sum_univ_two]; ring
  rw [e, e]
  have r0 : ∀ i j, sheet s ![1, 0] i j = s i j 0 := fun i j => by simp [sheet]
  have r1 : ∀ i j, sheet s ![0, 1] i j = s i j 1 := fun i j => by simp [sheet]
  simp only [r0, r1]
  linarith

/-- **Four ways to join two ports**: the same value, the opposite one, and the mirrors of these. Their squares add to twice what was at the two ports, so together they lose nothing. -/
theorem four_ways (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M 0 0 + M 1 1) ^ 2 + (M 1 0 - M 0 1) ^ 2 + (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) := by ring

end Distinctions.ClosedLoops
