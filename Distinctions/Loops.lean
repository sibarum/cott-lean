import Distinctions.Core

/-!
# What a loop says

Follow a loop once round from a place `x`. Each step is a distinction with one place known: `{x, k}` closes to the next
place, or `x` and the next place close to `k`, by `+` or by `*`. So each step adds, multiplies, takes from or divides
into something known.

* **The whole trip is `x ↦ (a·x + b)/(c·x + d)`** (`goes_trip`), and coming home asks that
  `c·x² + (d - a)·x - b = 0` (`home_iff`). Those three numbers are the loop's **code**.
* The code can have an answer that the loop cannot be followed to, because the way there divides by `0`
  (`blocked`). So coming home is the code *and* a way round.
* The code says how many answers there can be: a closing pair (`two_homes`), one (`one_home`), none, when every trip is off by
  the same amount (`drift_off`), or all of them (`still_home`).
* **Where the loop is started does not matter**: as many places come home (`home_around`), and the code is the same one
  seen from the new place (`form_around`, `disc_around`). **Backwards turns every sign**, up to scale (`form_back`).
* On unreduced pairs nothing is blocked, and a drift has one home after all, which is `1/0` (`drift_home`).
-/

namespace Distinctions

/-- `x ↦ (a·x + b)/(c·x + d)`, kept as its four numbers. -/
@[ext] structure Trip (K : Type*) where
  a : K
  b : K
  c : K
  d : K

namespace Trip

variable {K : Type*} [Field K]

/-- Going nowhere. -/
def stay : Trip K := ⟨1, 0, 0, 1⟩

/-- `M` and then `N`. -/
def andThen (M N : Trip K) : Trip K :=
  ⟨N.a * M.a + N.b * M.c, N.a * M.b + N.b * M.d, N.c * M.a + N.d * M.c, N.c * M.b + N.d * M.d⟩

def det (M : Trip K) : K := M.a * M.d - M.b * M.c

/-- Where the unreduced pair `p/q` goes. -/
def act (M : Trip K) (v : K × K) : K × K := (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- The code `[c, d - a, -b]` read at the unreduced pair `p/q`. It is `0` when the pair and where it goes are in proportion. -/
def form (M : Trip K) (v : K × K) : K := M.c * v.1 ^ 2 + (M.d - M.a) * v.1 * v.2 - M.b * v.2 ^ 2

/-- Whether the code has two different answers, one twice over, or none here, goes by this number. -/
def disc (M : Trip K) : K := (M.d - M.a) ^ 2 + 4 * M.c * M.b

/-- The trip back, up to scale. -/
def adj (M : Trip K) : Trip K := ⟨M.d, -M.b, -M.c, M.a⟩

def scale (u : K) (M : Trip K) : Trip K := ⟨u * M.a, u * M.b, u * M.c, u * M.d⟩

theorem det_andThen (M N : Trip K) : (M.andThen N).det = M.det * N.det := by
  simp only [det, andThen]; ring

theorem form_eq (M : Trip K) (v : K × K) : M.form v = v.1 * (M.act v).2 - v.2 * (M.act v).1 := by
  simp only [form, act]; ring

theorem stay_andThen (M : Trip K) : stay.andThen M = M := by ext <;> simp [stay, andThen]

theorem andThen_stay (M : Trip K) : M.andThen stay = M := by ext <;> simp [stay, andThen]

theorem andThen_assoc (L M N : Trip K) : (L.andThen M).andThen N = L.andThen (M.andThen N) := by
  ext <;> simp only [andThen] <;> ring

/-- **The code from somewhere else on the loop.** Go `M` and then `N`, or set out from where `M` arrives. -/
theorem form_around (M N : Trip K) (v : K × K) : (N.andThen M).form (M.act v) = M.det * (M.andThen N).form v := by
  simp only [form, act, andThen, det]; ring

theorem disc_around (M N : Trip K) : (N.andThen M).disc = (M.andThen N).disc := by
  simp only [disc, andThen]; ring

end Trip

/-- One step of a loop. A known value that multiplies, or is divided into, is not `0`. -/
inductive Step (K : Type*) [Field K]
  /-- `{x, k}` closes to the next place by `+`. -/
  | add (k : K)
  /-- `{x, k}` closes to the next place by `*`. -/
  | mul (k : Kˣ)
  /-- `x` and the next place close to `k` by `+`. -/
  | takeFrom (k : K)
  /-- `x` and the next place close to `k` by `*`. -/
  | into (k : Kˣ)

namespace Step

variable {K : Type*} [Field K]

/-- The step leads from `x` to `y`. -/
def Goes : Step K → K → K → Prop
  | add k, x, y => (ring K).join .split x k = y
  | mul k, x, y => (ring K).join .polarize x k = y
  | takeFrom k, x, y => (ring K).join .split x y = k
  | into k, x, y => (ring K).join .polarize x y = k

def trip : Step K → Trip K
  | add k => ⟨1, k, 0, 1⟩
  | mul k => ⟨k, 0, 0, 1⟩
  | takeFrom k => ⟨-1, k, 0, 1⟩
  | into k => ⟨0, k, 1, 0⟩

/-- The step the other way. -/
def back : Step K → Step K
  | add k => add (-k)
  | mul k => mul k⁻¹
  | takeFrom k => takeFrom k
  | into k => into k

theorem goes_iff (s : Step K) (x y : K) :
    s.Goes x y ↔ s.trip.c * x + s.trip.d ≠ 0 ∧ y * (s.trip.c * x + s.trip.d) = s.trip.a * x + s.trip.b := by
  cases s with
  | add k =>
    change x + k = y ↔ (0 : K) * x + 1 ≠ 0 ∧ y * (0 * x + 1) = 1 * x + k
    simp [eq_comm]
  | mul k =>
    change x * k = y ↔ (0 : K) * x + 1 ≠ 0 ∧ y * (0 * x + 1) = k * x + 0
    simp [eq_comm, mul_comm]
  | takeFrom k =>
    change x + y = k ↔ (0 : K) * x + 1 ≠ 0 ∧ y * (0 * x + 1) = -1 * x + k
    constructor
    · rintro rfl; simp
    · rintro ⟨-, h⟩; linear_combination h
  | into k =>
    change x * y = k ↔ (1 : K) * x + 0 ≠ 0 ∧ y * (1 * x + 0) = 0 * x + k
    constructor
    · intro h
      refine ⟨fun h0 => k.ne_zero ?_, by linear_combination h⟩
      rw [← h]; linear_combination y * h0
    · rintro ⟨-, h⟩; linear_combination h

theorem det_ne (s : Step K) : s.trip.det ≠ 0 := by
  cases s <;> simp [trip, Trip.det]

theorem back_goes (s : Step K) (x y : K) : s.back.Goes y x ↔ s.Goes x y := by
  cases s with
  | add k => change y + -k = x ↔ x + k = y; constructor <;> (rintro rfl; ring)
  | mul k =>
    change y * (k⁻¹ : Kˣ) = x ↔ x * k = y
    exact ⟨fun h => by rw [← h, Units.inv_mul_cancel_right], fun h => by rw [← h, Units.mul_inv_cancel_right]⟩
  | takeFrom k => change y + x = k ↔ x + y = k; rw [add_comm]
  | into k => change y * x = k ↔ x * y = k; rw [mul_comm]

theorem back_trip (s : Step K) : ∃ u : K, u ≠ 0 ∧ s.back.trip = s.trip.adj.scale u := by
  cases s with
  | add k => exact ⟨1, one_ne_zero, by ext <;> simp [back, trip, Trip.adj, Trip.scale]⟩
  | mul k => exact ⟨(k⁻¹ : Kˣ), Units.ne_zero _, by ext <;> simp [back, trip, Trip.adj, Trip.scale]⟩
  | takeFrom k => exact ⟨-1, by simp, by ext <;> simp [back, trip, Trip.adj, Trip.scale]⟩
  | into k => exact ⟨-1, by simp, by ext <;> simp [back, trip, Trip.adj, Trip.scale]⟩

end Step

/-- A way through several places: what a loop is before its ends are joined. -/
abbrev Way (K : Type*) [Field K] := List (Step K)

namespace Way

variable {K : Type*} [Field K]

/-- The way leads from `x` to `y`, with a value at every place between. -/
def Goes : Way K → K → K → Prop
  | [], x, y => y = x
  | s :: l, x, y => ∃ z, s.Goes x z ∧ Goes l z y

def trip : Way K → Trip K
  | [] => .stay
  | s :: l => s.trip.andThen (trip l)

/-- The way the other way. -/
def back (l : Way K) : Way K := (l.map Step.back).reverse

theorem goes_append (l m : Way K) (x y : K) : Goes (l ++ m) x y ↔ ∃ z, Goes l x z ∧ Goes m z y := by
  induction l generalizing x with
  | nil => simp [Goes]
  | cons s l ih => simp only [List.cons_append, Goes, ih]; tauto

theorem trip_append (l m : Way K) : trip (l ++ m) = (trip l).andThen (trip m) := by
  induction l with
  | nil => simp [trip, Trip.stay_andThen]
  | cons s l ih => simp [trip, ih, Trip.andThen_assoc]

theorem det_ne (l : Way K) : (trip l).det ≠ 0 := by
  induction l with
  | nil => simp [trip, Trip.stay, Trip.det]
  | cons s l ih => rw [trip, Trip.det_andThen]; exact mul_ne_zero s.det_ne ih

/-- **What the whole trip does.** -/
theorem goes_trip {l : Way K} {x y : K} (h : Goes l x y) :
    (trip l).c * x + (trip l).d ≠ 0 ∧ y * ((trip l).c * x + (trip l).d) = (trip l).a * x + (trip l).b := by
  induction l generalizing x with
  | nil => obtain rfl := h; simp [trip, Trip.stay]
  | cons s l ih =>
    obtain ⟨z, hz, hy⟩ := h
    obtain ⟨n₁, e₁⟩ := (s.goes_iff x z).1 hz
    obtain ⟨n₂, e₂⟩ := ih hy
    have e : (trip (s :: l)).c * x + (trip (s :: l)).d
        = (s.trip.c * x + s.trip.d) * ((trip l).c * z + (trip l).d) := by
      simp only [trip, Trip.andThen]; linear_combination -(trip l).c * e₁
    refine ⟨e ▸ mul_ne_zero n₁ n₂, ?_⟩
    rw [e]
    simp only [trip, Trip.andThen]
    linear_combination (s.trip.c * x + s.trip.d) * e₂ + (trip l).a * e₁

/-- There is only one place the way can lead to. -/
theorem goes_unique {l : Way K} {x y z : K} (h : Goes l x y) (h' : Goes l x z) : y = z := by
  obtain ⟨n, e⟩ := goes_trip h
  exact mul_right_cancel₀ n (e.trans (goes_trip h').2.symm)

/-- **Coming home**: the loop can be followed from `x`, and its code is `0` there. -/
theorem home_iff {l : Way K} {x : K} : Goes l x x ↔ (∃ y, Goes l x y) ∧ (trip l).form (x, 1) = 0 := by
  constructor
  · intro h
    refine ⟨⟨x, h⟩, ?_⟩
    simp only [Trip.form]
    linear_combination (goes_trip h).2
  · rintro ⟨⟨y, h⟩, hc⟩
    obtain ⟨n, e⟩ := goes_trip h
    have : y = x := mul_right_cancel₀ n (by simp only [Trip.form] at hc; linear_combination e - hc)
    exact this ▸ h

/-! ## Reading the code -/

/-- **A loop is a pair nobody drew.** Two different places that come home add to `-(d - a)/c` and multiply to `-b/c`. -/
theorem two_homes {l : Way K} {x y : K} (hx : Goes l x x) (hy : Goes l y y) (hxy : x ≠ y) (hc : (trip l).c ≠ 0) :
    Closes (ring K) x y (-((trip l).d - (trip l).a) / (trip l).c) (-(trip l).b / (trip l).c) := by
  have h₁ := (home_iff.1 hx).2
  have h₂ := (home_iff.1 hy).2
  simp only [Trip.form] at h₁ h₂
  have h : (trip l).c * (x + y) + ((trip l).d - (trip l).a) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination h₁ - h₂)
  constructor
  · change x + y = _
    rw [eq_div_iff hc]; linear_combination h
  · change x * y = _
    rw [eq_div_iff hc]; linear_combination x * h - h₁

/-- With no `x²` in the code there is one answer at most. -/
theorem one_home {l : Way K} {x : K} (hx : Goes l x x) (hc : (trip l).c = 0) (hn : (trip l).d - (trip l).a ≠ 0) :
    x = (trip l).b / ((trip l).d - (trip l).a) := by
  have h := (home_iff.1 hx).2
  simp only [Trip.form, hc] at h
  rw [eq_div_iff hn]; linear_combination h

/-- **With only a number left, every trip is off by the same amount**, whatever `x` is. -/
theorem drift_off {l : Way K} {x y : K} (h : Goes l x y) (hc : (trip l).c = 0) (hn : (trip l).d - (trip l).a = 0) :
    (trip l).d ≠ 0 ∧ y = x + (trip l).b / (trip l).d := by
  obtain ⟨n, e⟩ := goes_trip h
  simp only [hc, zero_mul, zero_add] at n e
  refine ⟨n, mul_right_cancel₀ n ?_⟩
  rw [e, add_mul, div_mul_cancel₀ _ n]; linear_combination -x * hn

/-- So nothing comes home, unless that number is `0`. -/
theorem drift_none {l : Way K} (hc : (trip l).c = 0) (hn : (trip l).d - (trip l).a = 0) (hb : (trip l).b ≠ 0) (x : K) :
    ¬ Goes l x x := fun h => by
  obtain ⟨n, e⟩ := drift_off h hc hn
  exact div_ne_zero hb n (by linear_combination -e)

/-- **With nothing left, wherever the loop can be followed from comes home.** -/
theorem still_home {l : Way K} {x y : K} (h : Goes l x y) (hc : (trip l).c = 0) (hn : (trip l).d - (trip l).a = 0)
    (hb : (trip l).b = 0) : y = x := by
  rw [(drift_off h hc hn).2, hb, zero_div, add_zero]

/-! ## Starting elsewhere, and going backwards -/

/-- **Where the loop is started does not matter.** Each place that comes home leads, along the first part, to exactly one that
comes home from there. The same holds from there back, so there are as many either way. -/
theorem home_around {l m : Way K} {x : K} (h : Goes (l ++ m) x x) : ∃! y, Goes l x y ∧ Goes m y x ∧ Goes (m ++ l) y y := by
  obtain ⟨y, h₁, h₂⟩ := (goes_append ..).1 h
  exact ⟨y, ⟨h₁, h₂, (goes_append ..).2 ⟨x, h₂, h₁⟩⟩, fun z hz => goes_unique hz.1 h₁⟩

/-- The code from elsewhere on the loop is the same one, seen from there. -/
theorem form_around (l m : Way K) (v : K × K) :
    (trip (m ++ l)).form ((trip l).act v) = (trip l).det * (trip (l ++ m)).form v := by
  rw [trip_append, trip_append, Trip.form_around]

theorem disc_around (l m : Way K) : (trip (m ++ l)).disc = (trip (l ++ m)).disc := by
  rw [trip_append, trip_append, Trip.disc_around]

theorem back_goes (l : Way K) (x y : K) : Goes (back l) y x ↔ Goes l x y := by
  induction l generalizing x with
  | nil => simp [back, Goes, eq_comm]
  | cons s l ih =>
    have : back (s :: l) = back l ++ [s.back] := by simp [back]
    simp only [this, goes_append, ih, Goes, Step.back_goes]
    constructor
    · rintro ⟨z, h, w, hw, rfl⟩; exact ⟨z, hw, h⟩
    · rintro ⟨z, hz, h⟩; exact ⟨z, h, x, hz, rfl⟩

theorem back_trip (l : Way K) : ∃ u : K, u ≠ 0 ∧ trip (back l) = (trip l).adj.scale u := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by ext <;> simp [back, trip, Trip.stay, Trip.adj, Trip.scale]⟩
  | cons s l ih =>
    obtain ⟨u, hu, e⟩ := ih
    obtain ⟨t, ht, f⟩ := s.back_trip
    have : back (s :: l) = back l ++ [s.back] := by simp [back]
    refine ⟨t * u, mul_ne_zero ht hu, ?_⟩
    rw [this, trip_append, e]
    simp only [trip, Trip.andThen_stay, f]
    ext <;> simp only [Trip.andThen, Trip.adj, Trip.scale] <;> ring

/-- **Backwards, every sign of the code turns**, up to scale. -/
theorem form_back (l : Way K) : ∃ u : K, u ≠ 0 ∧ ∀ v, (trip (back l)).form v = -u * (trip l).form v := by
  obtain ⟨u, hu, e⟩ := back_trip l
  refine ⟨u, hu, fun v => ?_⟩
  rw [e]; simp only [Trip.form, Trip.adj, Trip.scale]; ring

/-! ## `1/0` -/

/-- **A drift has one home among unreduced pairs, and it is `1/0`.** -/
theorem drift_home {l : Way K} (hc : (trip l).c = 0) (hn : (trip l).d - (trip l).a = 0) (hb : (trip l).b ≠ 0)
    (v : K × K) : (trip l).form v = 0 ↔ v.2 = 0 := by
  simp only [Trip.form, hc, hn]
  constructor
  · intro h
    have : (trip l).b * v.2 ^ 2 = 0 := by linear_combination -h
    simpa [hb] using this
  · intro h; simp [h]

/-- `x + 1 = x` holds for no number, and the one unreduced pair its code allows is `1/0`. -/
theorem add_one_home : (∀ x : ℚ, ¬ Goes [.add 1] x x) ∧
    ∀ v : ℚ × ℚ, (trip [.add 1]).form v = 0 ↔ v.2 = 0 := by
  refine ⟨drift_none ?_ ?_ ?_, drift_home ?_ ?_ ?_⟩ <;> simp [trip, Step.trip, Trip.andThen, Trip.stay]

/-- The same loop, started one place on after turning everything over: `1/(1/x + 1) = x`. -/
def turned : Way ℚ := [.into 1, .add 1, .into 1]

/-- **An answer that cannot be reached.** The code of `1/(1/x + 1) = x` is `x²`, so `0` answers it. But the first step from `0`
divides by it, and nothing comes home. -/
theorem blocked : (∀ x, (trip turned).form (x, 1) = x ^ 2) ∧ ∀ x, ¬ Goes turned x x := by
  have e (x : ℚ) : (trip turned).form (x, 1) = x ^ 2 := by
    simp [turned, trip, Step.trip, Trip.andThen, Trip.stay, Trip.form]
  refine ⟨e, fun x h => ?_⟩
  have h0 : x = 0 := by simpa [e] using (home_iff.1 h).2
  subst h0
  obtain ⟨z, hz, -⟩ := h
  change (0 : ℚ) * z = ((1 : ℚˣ) : ℚ) at hz
  simp at hz

/-- Started after its first step, the same loop is the drift: its code is a number and nothing else. -/
theorem turned_is_drift (x : ℚ) : (trip ([.add 1, .into 1] ++ [.into 1] : Way ℚ)).form (x, 1) = -1 := by
  simp [trip, Step.trip, Trip.andThen, Trip.stay, Trip.form]

end Way

end Distinctions
