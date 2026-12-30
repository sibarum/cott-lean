import Distinctions.Filter
import Distinctions.TwoAnswers

/-!
# The number that leaves the far end alone comes from steps that can be undone

`TwoAnswers.lean` assumes that its graph `r / z + s / y = 1 / x` leaves the far end as it was for *some* `s`. Here that number is supplied by the filter of `Filter.lean`.

Take the light and one record that says *passed*, and allow only these steps (`Steps`): the light meets the filter; the record's values are renamed by a turn, so that opposites stay
opposites; and the two trade places, since which of them is called the record is not a fact. Then:

* **Every such step can be undone by such steps** (`undo`), and keeps the sum of squares (`steps_whole`).
* **The graph is three meetings** (`built`). The light meets the filter, meets it again with the record renamed, and then the record acts as a filter on the light. The renaming
  makes the record turn only part of the way, and how far it turns is `r : s`.
* **These are the only ones that leave the far end as it was** (`quiet_iff`): the graph with `r` and `s` does so exactly when it is made of such steps.

So "for each `r` there is some `s`" can be replaced by one statement that names no number: **a step at the near end that can be undone leaves the far end as it was** (`Quiet`).
The squared rule follows (`squared_rule_of_undoing`), and meets it (`born_quiet`).

The price: these steps act on a table, a pair for the light beside each answer of the record, and turning the record adds its entries. So adding is back, in what a step is and not
in what the outcomes are. `Quiet` is assumed here, and derived in `EitherOrder.lean` from the order of asking not being a fact.
-/

namespace Distinctions.Undoing

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.Filter Distinctions.TwoAnswers

/-! ## Steps -/

/-- Rename the values of the record. -/
def turnRecord (R : Matrix (Fin 2) (Fin 2) ℝ) (M : Both) : Both := fun a i => R a 0 * M 0 i + R a 1 * M 1 i

/-- The light and the record trade places. -/
def trade (M : Both) : Both := fun a i => M i a

/-- What the filter, renaming the record and trading places can do. -/
inductive Steps : (Both → Both) → Prop
  | meet (u : Fin 2 → ℝ) (h : Filter.sq u = 1) : Steps (step u)
  | turn (R : Matrix (Fin 2) (Fin 2) ℝ) (h : Rᵀ * R = 1) : Steps (turnRecord R)
  | trade : Steps trade
  | next {f g : Both → Both} : Steps f → Steps g → Steps (g ∘ f)

/-- A turn or a mirror, and nothing else, is a renaming that keeps opposites opposite, once its size is set to `1`. -/
theorem turn_keeps {R : Matrix (Fin 2) (Fin 2) ℝ} (h : Rᵀ * R = 1) : Keeps R := (keeps_iff R).2 ⟨1, one_ne_zero, by rw [h, one_smul]⟩

theorem turn_entries {R : Matrix (Fin 2) (Fin 2) ℝ} (h : Rᵀ * R = 1) :
    R 0 0 ^ 2 + R 1 0 ^ 2 = 1 ∧ R 0 0 * R 0 1 + R 1 0 * R 1 1 = 0 ∧ R 0 1 ^ 2 + R 1 1 ^ 2 = 1 := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
  exact ⟨by linear_combination a, b, by linear_combination c⟩

/-- **Every step can be undone by steps.** -/
theorem undo {f : Both → Both} (h : Steps f) : ∃ g, Steps g ∧ ∀ M, g (f M) = M := by
  induction h with
  | meet u h => exact ⟨_, .meet u h, step_twice h⟩
  | turn R h =>
    refine ⟨_, .turn Rᵀ (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 h), fun M => ?_⟩
    obtain ⟨a, b, c⟩ := turn_entries h
    funext r i
    fin_cases r <;> simp [turnRecord]
    · linear_combination M 0 i * a + M 1 i * b
    · linear_combination M 0 i * b + M 1 i * c
  | trade => exact ⟨_, .trade, fun _ => rfl⟩
  | next _ _ hf hg =>
    obtain ⟨f', Sf, ef⟩ := hf
    obtain ⟨g', Sg, eg⟩ := hg
    exact ⟨_, .next Sg Sf, fun M => by simp only [Function.comp_apply, eg, ef]⟩

/-- The sum of squares over the whole table. -/
def total (M : Both) : ℝ := Filter.sq (M 0) + Filter.sq (M 1)

/-- **Steps keep the sum of squares.** -/
theorem steps_whole {f : Both → Both} (h : Steps f) : ∀ M, total (f M) = total M := by
  induction h with
  | meet u h => exact step_whole h
  | turn R h =>
    intro M
    obtain ⟨a, b, c⟩ := turn_entries h
    simp only [total, Filter.sq, turnRecord]
    linear_combination (M 0 0 ^ 2 + M 0 1 ^ 2) * a + 2 * (M 0 0 * M 1 0 + M 0 1 * M 1 1) * b + (M 1 0 ^ 2 + M 1 1 ^ 2) * c
  | trade => intro M; simp only [total, Filter.sq, trade]; ring
  | next _ _ hf hg => intro M; rw [Function.comp_apply, hg, hf]

/-- Steps are linear. -/
theorem steps_linear {f : Both → Both} (h : Steps f) : ∀ (a b : ℝ) (M N : Both), f (a • M + b • N) = a • f M + b • f N := by
  induction h with
  | meet u h =>
    intro a b M N
    funext r i
    fin_cases r <;> simp [step, along, dot] <;> ring
  | turn R h => intro a b M N; funext r i; simp [turnRecord]; ring
  | trade => intro a b M N; rfl
  | next _ _ hf hg => intro a b M N; simp only [Function.comp_apply, hf, hg]

/-! ## The graph is three meetings -/

/-- What the table reads for `y` at the record and `z` at the light. -/
def reads (y z : Fin 2 → ℝ) (M : Both) : ℝ := y 0 * dot z (M 0) + y 1 * dot z (M 1)

/-- The near end of a shared port: the opposite of what is at the far end, with the record at *passed*. -/
def near (v : Fin 2 → ℝ) : Both := before (opp v)

/-- **The graph is made of steps that can be undone**: two meetings with the filter, the second with the record renamed, and one where the record is the filter. -/
theorem built {r s : ℝ} (hs : s ≠ 0) (h : r ^ 2 + s ^ 2 = 1) :
    ∃ f, Steps f ∧ ∀ y z v, reads y z (f (near v)) = (s * y 1 * z 0 + r * y 0 * z 1) * v 0 - y 0 * z 0 * v 1 := by
  have p : 0 < (1 + r) / 2 := by
    have : 0 < s ^ 2 := by positivity
    nlinarith
  set c := √((1 + r) / 2) with hc
  have c2 : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt p.le
  have c0 : c ≠ 0 := (Real.sqrt_pos.2 p).ne'
  obtain ⟨d, hd⟩ : ∃ d, 2 * c * d = -s := ⟨-s / (2 * c), by field_simp⟩
  have d2 : d ^ 2 = (1 - r) / 2 := by
    have : 4 * c ^ 2 * (d ^ 2 - (1 - r) / 2) = 0 := by linear_combination (2 * c * d - s) * hd + h - 2 * (1 - r) * c2
    have q : 4 * c ^ 2 ≠ 0 := by positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left q)
  have one : c ^ 2 + d ^ 2 = 1 := by rw [c2, d2]; ring
  have e : Filter.sq ![1, 0] = 1 := by simp [Filter.sq]
  have R1 : (!![c, -d; d, c] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![c, -d; d, c] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination one | ring1
  have R2 : (!![c, d; -d, c] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![c, d; -d, c] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination one | ring1
  refine ⟨_, .next (.next (.next (.next (.next (.next (.meet _ e) (.turn _ R1)) (.meet _ e)) (.turn _ R2)) .trade) (.meet _ e)) .trade, fun y z v => ?_⟩
  simp [reads, near, before, step, along, dot, opp, turnRecord, trade]
  linear_combination -(y 0 * z 0 * v 1) * one + y 0 * z 1 * v 0 * (c2 - d2) - y 1 * z 0 * v 0 * hd

/-! ## Only these leave the far end as it was -/

/-- **A step at the near end that can be undone leaves the far end as it was**, whichever graph says what it says. -/
def Quiet (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ f, Steps f → ∀ G : Tree ℝ Three, (∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (f (near v)) = 0)) → ∃ K J, Asked D A G K J

theorem forks_of_quiet {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (Q : Quiet D A) : Forks D A := fun r r0 r1 => by
  have p : 0 < 1 - r ^ 2 := by nlinarith
  have s0 := (Real.sqrt_pos.2 p).ne'
  obtain ⟨f, Sf, hf⟩ := built (r := r) s0 (by rw [Real.sq_sqrt p.le]; ring)
  exact ⟨_, s0, Q f Sf _ fun y z v hy hz hv => by rw [hf, left, fork_fits r0.ne' s0 hy hz hv]⟩

/-- What the steps read is linear at the far end. -/
theorem reads_linear {f : Both → Both} (h : Steps f) (y z v : Fin 2 → ℝ) :
    reads y z (f (near v)) = v 0 * reads y z (f (near ![1, 0])) + v 1 * reads y z (f (near ![0, 1])) := by
  have e : near v = v 0 • near ![1, 0] + v 1 • near ![0, 1] := by
    funext a i; fin_cases a <;> fin_cases i <;> simp [near, before, opp]
  conv_lhs => rw [e, steps_linear h]
  simp [reads, dot]; ring

theorem total_near {f : Both → Both} (h : Steps f) (v : Fin 2 → ℝ) : total (f (near v)) = v 0 ^ 2 + v 1 ^ 2 := by
  rw [steps_whole h]; simp [total, near, before, Filter.sq, opp]; ring

/-- How often the record gives `y` and the far end `v`: the squared rule for what steps leave. -/
noncomputable def stepK (f : Both → Both) (y v : Fin 2 → ℝ) : ℝ := ((y 0 * f (near v) 0 0 + y 1 * f (near v) 1 0) ^ 2 + (y 0 * f (near v) 0 1 + y 1 * f (near v) 1 1) ^ 2) /
  (2 * ((y 0 ^ 2 + y 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)))

/-- The same, with the light giving `z` as well. -/
noncomputable def stepJ (f : Both → Both) (y z v : Fin 2 → ℝ) : ℝ := reads y z (f (near v)) ^ 2 / (2 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)))

/-- The squared rule for everything steps can reach. -/
theorem born_steps {f : Both → Both} (Sf : Steps f) {G : Tree ℝ Three} (hG : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (f (near v)) = 0)) :
    Asked born (fun _ => 1 / 2) G (stepK f) (stepJ f) := by
  have c : ∀ y : Fin 2 → ℝ, (opp y) 0 ^ 2 + (opp y) 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y => by simp [opp]; ring
  unfold stepK stepJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y v hy hv
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    have t := total_near Sf v
    simp only [total, Filter.sq] at t
    rw [c, ← add_div, div_eq_div_iff (by positivity) two_ne_zero]
    simp only [opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * (y 0 ^ 2 + y 1 ^ 2) * t
  · intro y z v hy hz hv
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    have d := (sq_pos hz).ne'
    rw [c, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    simp only [reads, dot, opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro y z v hy hz hv l
    simp only [(hG y z v hy hz hv).1 l]; simp
  · rintro y z hy hz ⟨u, u0, hu⟩
    rw [hG y z u hy hz u0, reads_linear Sf] at hu
    set a := reads y z (f (near ![1, 0])) with ha
    set b := reads y z (f (near ![0, 1])) with hb
    have w0 : (![-b, a] : Fin 2 → ℝ) ≠ 0 := fun e => hu (by
      have p := congrFun e 0
      have q := congrFun e 1
      simp at p q
      rw [p, q]; ring)
    have L : left G y z = (Tree.holds ![-b, a] w0 : Tree ℝ Unit).says := left_eq hy hz fun v hv => by
      rw [hG y z v hy hz hv, reads_linear Sf, ← ha, ← hb]
      change _ ↔ -b * v 1 - a * v 0 = 0
      constructor <;> intro h <;> linear_combination -h
    have qy := sq_pos hy
    have qz := sq_pos hz
    have q := sq_pos w0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq] at q
    refine ⟨(b ^ 2 + a ^ 2) / (2 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2))), by positivity, fun v hv => ?_⟩
    have qv := sq_pos hv
    rw [L, born_eq (R := (Tree.holds ![-b, a] w0 : Tree ℝ Unit).says) w0 (fun _ => Iff.rfl), share, reads_linear Sf, ← ha, ← hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    field_simp
    ring

theorem born_quiet : Quiet born fun _ => 1 / 2 := fun _ Sf _ hG => ⟨_, _, born_steps Sf hG⟩

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A)
include O

/-- **The squared rule, from steps that can be undone.** -/
theorem squared_rule_of_undoing (Q : Quiet D A) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_two_answers O (forks_of_quiet Q) w0 h hv

/-- **The graph leaves the far end as it was exactly when it is made of steps that can be undone.** -/
theorem quiet_iff (H : Asks D A) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : (∃ K J, Asked D A (fork r s) K J) ↔
    ∃ f, Steps f ∧ ∀ y z v, reads y z (f (near v)) = (s * y 1 * z 0 + r * y 0 * z 1) * v 0 - y 0 * z 0 * v 1 := by
  constructor
  · rintro ⟨K, J, Q⟩
    exact built hs (size_forced O H hr hs Q)
  · rintro ⟨f, Sf, hf⟩
    have one : r ^ 2 + s ^ 2 = 1 := by
      have t := total_near Sf ![1, 0]
      have a := hf ![1, 0] ![1, 0] ![1, 0]
      have b := hf ![1, 0] ![0, 1] ![1, 0]
      have c := hf ![0, 1] ![1, 0] ![1, 0]
      have d := hf ![0, 1] ![0, 1] ![1, 0]
      simp [reads, dot] at a b c d
      simp [total, Filter.sq, a, b, c, d] at t
      linear_combination t
    have B := born_asked hr hs one
    refine ⟨_, _, ⟨fun y v hy hv => by rw [half O hv]; exact B.one_first y v hy hv, B.one_second, B.never, fun y z hy hz hu => ?_⟩⟩
    obtain ⟨t, t0, ht⟩ := B.found y z hy hz hu
    refine ⟨t, t0, fun v hv => ?_⟩
    rw [ht v hv, ← left_says _ hy hz]
    obtain ⟨w, w0, hw⟩ := one_value (feed (feed (fork r s) (.holds y hy)) (.holds z hz)) (by
      obtain ⟨u, -, h⟩ := hu
      exact ⟨u, by rw [left_says]; exact h⟩)
    rw [born_eq w0 hw, squared_rule_of_chains O H w0 hw hv, share]
end

end Distinctions.Undoing
