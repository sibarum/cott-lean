import Distinctions.ClosingOdds

/-!
# Two routes, and what lies between them

Light meets a filter and then the same filter again, with the same record. In between it is on two routes at once: aligned with the filter, with the record at *passed*, or aligned with the opposite, with the record at
*stopped*. The two meetings share two ports, so this is a closed loop, read by the rule of two rounds. `a` and `b` are what each route does to the pair that is carried along it.

**The routes add** (`routes_add`). That is not put in here. It is what the rule for loops comes to.

**With real numbers, two routes can differ only by a sign** (`only_sign`), if opposites are to stay opposites. So something that turns the pair by half a turn when it is carried round is all that can lie between them. Everything in between needs `i`.

**That sign decides what can come out** (`between_decides`). Light at `1` comes out at `1` always, and with the sign on one route it never does. The sign on both routes changes nothing (`both_routes`), so what counts is whether it is between them.
One loop cannot tell that the sign is there (`one_loop_blind`).

**A record of the route hides it** (`kept_hides`). If one more unused record meets the light on the way, the odds of what comes out are the same with the sign and without. It is not gone: asked together with that record it shows again (`asked_together`).

These are the odds of ordinary quantum mechanics, where this is known as interference round a fluxon, and as erasing a record. Not shown: that anything in the graph puts such a sign there, and which outcome occurs.
-/

namespace Distinctions.TwoRoutes

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Record Distinctions.ClosedLoops Distinctions.ClosingOdds
open Distinctions.Filter (dot)

/-- What the first meeting leaves of light `v` and record `m`, after the routes have done `a` and `b`. -/
def carried (a b : ℝ) (v m : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ![a, b] i * leaves v m i j

/-- The graph says this of what comes out, `z` at the light and `y` at the record. **The loop between the meetings is read by the rule of two rounds.** -/
def Through (a b : ℝ) (v m y z : Fin 2 → ℝ) : Prop := TwoRounds (loop (carried a b v m) (takes z y))

/-- What one route alone reads. -/
def route (v m y z : Fin 2 → ℝ) (k : Fin 2) : ℝ := v k * z k * dot y m

/-- **The two routes add.** -/
theorem routes_add (a b : ℝ) (v m y z : Fin 2 → ℝ) : Through a b v m y z ↔ a * route v m y z 0 + b * route v m y z 1 = 0 := by
  rw [Through, ← loop_iff two_ne_zero]
  have : added (carried a b v m) (takes z y) = a * route v m y z 0 + b * route v m y z 1 := by
    simp [added, carried, leaves, takes, meeting_eq, Ports.equal, Fin.sum_univ_two, dot, opp, route]; ring
  rw [this]

/-- What is read at the two ports that come out. -/
def comes (a b : ℝ) (v m : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![m 0 * (a * v 0), m 0 * (b * v 1); m 1 * (a * v 0), m 1 * (b * v 1)]

theorem through_iff (a b : ℝ) (v m y z : Fin 2 → ℝ) : Through a b v m y z ↔ at2 (comes a b v m) y z = 0 := by
  rw [routes_add]
  have : a * route v m y z 0 + b * route v m y z 1 = at2 (comes a b v m) y z := by simp [route, at2, comes, dot]; ring
  rw [this]

/-- With the same on both routes the filter undoes itself. -/
theorem same_routes (v m y z : Fin 2 → ℝ) : Through 1 1 v m y z ↔ dot z v * dot y m = 0 := by
  rw [routes_add]
  have : 1 * route v m y z 0 + 1 * route v m y z 1 = dot z v * dot y m := by simp [route, dot]; ring
  rw [this]

/-- **What sits on both routes is not between them**, and changes nothing. -/
theorem both_routes (a b : ℝ) (v m y z : Fin 2 → ℝ) : Through (-a) (-b) v m y z ↔ Through a b v m y z := by
  rw [routes_add, routes_add]; constructor <;> intro h <;> linear_combination -h

/-- **With real numbers the routes can differ only by a sign.** -/
theorem only_sign {a b : ℝ} (k : Keeps !![a, 0; 0, b]) : b = a ∨ b = -a := by
  obtain ⟨z, -, h⟩ := (keeps_iff _).1 k
  have x := congrFun (congrFun h 0) 0
  have y := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at x y
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination y - x)

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

/-- **One loop cannot tell that half a turn is in it**: it closes the same way always, as with no turn. -/
theorem one_loop_blind {J α β} (Q : TwoAsked D (Joined (turn π)) J α β) : J ![1, 0] ![1, 1] = 1 := by
  rw [(turn_closes O H Q).1, cos_pi]; norm_num

/-- **A sign between the routes decides what can come out.** The light is at `1`, and the record was not used. `J` is without the sign and `J'` with it. -/
theorem between_decides {J α β J' α' β'} (Q : TwoAsked D (Through 1 1 ![1, 1] ![1, 0]) J α β) (Q' : TwoAsked D (Through 1 (-1) ![1, 1] ![1, 0]) J' α' β') :
    (J ![1, 0] ![1, 1] = 1 ∧ J ![1, 0] ![-1, 1] = 0) ∧ J' ![1, 0] ![1, 1] = 0 ∧ J' ![1, 0] ![-1, 1] = 1 := by
  have i : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have p : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have m : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have a := two_ports O H (through_iff _ _ _ _) Q i p
  have b := two_ports O H (through_iff _ _ _ _) Q i m
  have c := two_ports O H (through_iff _ _ _ _) Q' i p
  have d := two_ports O H (through_iff _ _ _ _) Q' i m
  norm_num [at2, comes, size] at a b c d
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ## A record of the route -/

/-- One more record, not used before, meets the light between the two meetings, and then gives `w`. What is on the routes is then `w 0` and `s w 1`. The filter's own record is asked for *passed*. -/
def Kept (s : ℝ) (v w z : Fin 2 → ℝ) : Prop := Through (w 0) (s * w 1) v ![1, 0] ![1, 0] z

omit O H in
theorem kept_iff (s : ℝ) (v w z : Fin 2 → ℝ) : Kept s v w z ↔ at2 !![v 0, 0; 0, s * v 1] w z = 0 := by
  rw [Kept, routes_add]
  have : w 0 * route v ![1, 0] ![1, 0] z 0 + s * w 1 * route v ![1, 0] ![1, 0] z 1 = at2 !![v 0, 0; 0, s * v 1] w z := by simp [route, at2, dot]; ring
  rw [this]

theorem kept_odds {s : ℝ} (hs : s ^ 2 = 1) {v : Fin 2 → ℝ} {J α β} (Q : TwoAsked D (Kept s v) J α β) {w z : Fin 2 → ℝ} (hw : w ≠ 0) (hz : z ≠ 0) :
    J w z * ((w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) = (w 0 * (v 0 * z 0) + s * (w 1 * (v 1 * z 1))) ^ 2 := by
  have a := two_ports O H (kept_iff s v) Q hw hz
  simp [at2, size] at a
  linear_combination a + J w z * ((w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2)) * v 1 ^ 2 * (1 - hs) - J w z * ((w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2)) * v 1 ^ 2

/-- **A record of the route hides the sign.** Whatever that record is asked for, what comes out at the light has the same odds with the sign and without. -/
theorem kept_hides {s : ℝ} (hs : s ^ 2 = 1) {v : Fin 2 → ℝ} {J α β} (Q : TwoAsked D (Kept s v) J α β) {w z : Fin 2 → ℝ} (hw : w ≠ 0) (hz : z ≠ 0) :
    (J w z + J (opp w) z) * ((z 0 ^ 2 + z 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) = (v 0 * z 0) ^ 2 + (v 1 * z 1) ^ 2 := by
  have a := kept_odds O H hs Q hw hz
  have b := kept_odds O H hs Q (Polarizers.opp_ne hw) hz
  rw [Askable.sq_opp] at b
  simp only [opp, Matrix.cons_val_zero, Matrix.cons_val_one] at b
  refine mul_left_cancel₀ (sq_pos hw).ne' ?_
  simp only [opp]
  linear_combination a + b + (w 0 ^ 2 + w 1 ^ 2) * (v 1 * z 1) ^ 2 * hs

/-- **The sign is not gone.** Light at `1`, asked for `1` together with that record: half the time without the sign, and never with it. -/
theorem asked_together {J α β J' α' β'} (Q : TwoAsked D (Kept 1 ![1, 1]) J α β) (Q' : TwoAsked D (Kept (-1) ![1, 1]) J' α' β') :
    J ![1, 1] ![1, 1] = 1 / 2 ∧ J' ![1, 1] ![1, 1] = 0 := by
  have p : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have a := kept_odds O H (by norm_num) Q p p
  have b := kept_odds O H (by norm_num) Q' p p
  norm_num at a b
  constructor <;> linarith

/-- The squares meet it all, for light and records that are values. -/
theorem met {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {v m : Fin 2 → ℝ} (hv : v ≠ 0) (hm : m ≠ 0) : ∃ J α β, TwoAsked D (Through a b v m) J α β := by
  refine two_met O H (through_iff a b v m) ?_
  have e : size (comes a b v m) = (m 0 ^ 2 + m 1 ^ 2) * ((a * v 0) ^ 2 + (b * v 1) ^ 2) := by simp [size, comes]; ring
  have w : (![a * v 0, b * v 1] : Fin 2 → ℝ) ≠ 0 := fun h => hv (by
    have x := congrFun h 0
    have y := congrFun h 1
    simp [ha, hb] at x y
    ext i; fin_cases i <;> simp [x, y])
  have q := sq_pos w
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q
  rw [e]
  exact mul_ne_zero (sq_pos hm).ne' q.ne'
end

end Distinctions.TwoRoutes
