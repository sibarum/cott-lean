import Distinctions.Kept
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Loops with division in them

`Kept.lean` keeps a loop of sums, products and whole powers. Here a loop may divide as well, as `x = 1 - 1/x^4` does. Follow it round and each line
is a fraction in `x`. A fit is *sound* if everything that is divided by can be undone. In a field any other fit asks for `0/0` somewhere
(`sound_or_zero_over_zero`).

Two polynomials say it all: what is *missing* after going round, and the *bar*, which is everything that must not be `0`.

* **Where a loop fits** (`sound_iff`): exactly where the bar can be undone and what is missing is `0`.
* **Take out of what is missing all it shares with the bar** (`strip`). That is done by common divisors, and nothing is factored.
* **Then every loop has an answer** (`divided_cases`): almost anything fits, or nothing ever will, or what is left can be kept. If it is kept it disturbs
  nothing, and says no more than the loop does.
-/

namespace Distinctions.Ledger.Divided

open Polynomial

/-! ## Following a loop round -/

/-- A line that can be followed: anything but an opened pair. A power has to be a whole number, written as one. -/
def Followed (e : Book ℕ) (i : ℕ) : Prop :=
  match e i with
  | .blank => False
  | .opened _ _ _ => False
  | .acted .polarize n _ => ∃ k : ℕ, e n = .whole k
  | _ => True

/-- The lines `L` go round once, through `x`, which is defined as `d`. They may divide. -/
structure Round (e : Book ℕ) (x d : ℕ) (L : Set ℕ) : Prop where
  here : x ∈ L
  loops : e x = .defined d
  apart : ∀ i ∉ L, ∀ j ∈ (e i).mentions, j ∉ L
  followed : ∀ i ∈ L, i ≠ x → Followed e i
  before : ∀ i ∈ L, i ≠ x → ∀ j ∈ (e i).mentions, j ∉ L ∨ j = x ∨ j < i
  finite : L.Finite

/-- What to write on a line, given the others. -/
noncomputable def follow {F : Type*} [Field F] (e : Book ℕ) (i : ℕ) (u : ℕ → F) : F :=
  match e i with
  | .whole n => n
  | .closed .split l r => u l + u r
  | .closed .polarize l r => u l * u r
  | .completed .split t s => u t - u s
  | .completed .polarize t s => u t / u s
  | .acted .split n y => u n * u y
  | .acted .polarize n y => match e n with
    | .whole k => u y ^ k.toNat
    | _ => 0
  | .defined d => u d
  | _ => 0

theorem follow_congr {F : Type*} [Field F] {e : Book ℕ} {i : ℕ} {u w : ℕ → F} (h : ∀ j ∈ (e i).mentions, u j = w j) :
    follow e i u = follow e i w := by
  unfold follow
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at h <;>
    simp_all [Entry.mentions]

variable {K : Type*} [Field K] {e : Book ℕ} {x d : ℕ} {L : Set ℕ} {v : ℕ → K}

/-- A reading of a loop: every line in it as a fraction in `x`, and every other line as the number it was. -/
structure Follows (e : Book ℕ) (x : ℕ) (L : Set ℕ) (v : ℕ → K) (u : ℕ → RatFunc K) : Prop where
  self : u x = RatFunc.X
  old : ∀ i ∉ L, u i = RatFunc.C (v i)
  goes : ∀ i ∈ L, i ≠ x → u i = follow e i u

/-- **Every loop can be followed.** -/
theorem loop_follows (h : Round e x d L) (v : ℕ → K) : ∃ u : ℕ → RatFunc K, Follows e x L v u := by
  classical
  let step : ∀ i : ℕ, (∀ j, j < i → RatFunc K) → RatFunc K := fun i ih =>
    if i ∈ L then if i = x then RatFunc.X else
      follow e i fun j => if hj : j < i then ih j hj else if j = x then RatFunc.X else RatFunc.C (v j)
    else RatFunc.C (v i)
  let u : ℕ → RatFunc K := (wellFounded_lt (α := ℕ)).fix step
  have eq : ∀ i, u i = step i fun j _ => u j := fun i => (wellFounded_lt (α := ℕ)).fix_eq step i
  have ux : u x = RatFunc.X := by rw [eq]; simp [step, h.here]
  have uo : ∀ i ∉ L, u i = RatFunc.C (v i) := fun i hi => by rw [eq]; simp [step, hi]
  refine ⟨u, ux, uo, fun i hi hx => ?_⟩
  rw [eq]
  simp only [step, if_pos hi, if_neg hx]
  refine follow_congr fun j hj => ?_
  by_cases lt : j < i
  · simp [lt]
  · rcases h.before i hi hx j hj with o | o | o
    · have : j ≠ x := fun e => o (e ▸ h.here)
      simp [lt, this, uo j o]
    · subst o; simp [lt, ux]
    · exact absurd o lt

/-! ## A fraction, worked out at a place -/

section Place
variable {A : Type*} [CommRing A] [Algebra K A]

/-- The fraction `r` comes to `a` where `x` is `z`: written some way over something that can be undone there. -/
def Comes (z : A) (r : RatFunc K) (a : A) : Prop :=
  ∃ p q : K[X], IsUnit (aeval z q) ∧ r * algebraMap K[X] (RatFunc K) q = algebraMap K[X] (RatFunc K) p ∧ a * aeval z q = aeval z p

variable {z : A} {r r' : RatFunc K} {a b : A}

theorem Comes.unique (h : Comes z r a) (h' : Comes z r b) : a = b := by
  obtain ⟨p, q, hq, hr, ha⟩ := h
  obtain ⟨p', q', hq', hr', hb⟩ := h'
  have e : p * q' = p' * q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← hr, ← hr']; ring
  have e := congrArg (aeval z) e
  rw [map_mul, map_mul, ← ha, ← hb] at e
  exact (hq.mul hq').mul_right_cancel (by linear_combination e)

theorem comes_poly (p : K[X]) : Comes z (algebraMap K[X] (RatFunc K) p) (aeval z p) := ⟨p, 1, by simp, by simp, by simp⟩

theorem comes_self : Comes z (RatFunc.X : RatFunc K) z := by simpa using comes_poly (z := z) (X : K[X])

theorem comes_const (c : K) : Comes z (RatFunc.C c) (algebraMap K A c) := by simpa using comes_poly (z := z) (C c)

theorem comes_whole (n : ℤ) : Comes z (n : RatFunc K) (n : A) := by simpa using comes_poly (z := z) (n : K[X])

theorem Comes.add (h : Comes z r a) (h' : Comes z r' b) : Comes z (r + r') (a + b) := by
  obtain ⟨p, q, hq, hr, ha⟩ := h
  obtain ⟨p', q', hq', hr', hb⟩ := h'
  refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact hq.mul hq', ?_, ?_⟩
  · simp only [map_mul, map_add, ← hr, ← hr']; ring
  · simp only [map_mul, map_add, ← ha, ← hb]; ring

theorem Comes.sub (h : Comes z r a) (h' : Comes z r' b) : Comes z (r - r') (a - b) := by
  obtain ⟨p, q, hq, hr, ha⟩ := h
  obtain ⟨p', q', hq', hr', hb⟩ := h'
  refine ⟨p * q' - p' * q, q * q', by rw [map_mul]; exact hq.mul hq', ?_, ?_⟩
  · simp only [map_mul, map_sub, ← hr, ← hr']; ring
  · simp only [map_mul, map_sub, ← ha, ← hb]; ring

theorem Comes.mul (h : Comes z r a) (h' : Comes z r' b) : Comes z (r * r') (a * b) := by
  obtain ⟨p, q, hq, hr, ha⟩ := h
  obtain ⟨p', q', hq', hr', hb⟩ := h'
  refine ⟨p * p', q * q', by rw [map_mul]; exact hq.mul hq', ?_, ?_⟩
  · simp only [map_mul, ← hr, ← hr']; ring
  · simp only [map_mul, ← ha, ← hb]; ring

theorem Comes.pow (h : Comes z r a) (k : ℕ) : Comes z (r ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using comes_whole (K := K) (z := z) 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Comes.div [Nontrivial A] (h : Comes z r a) (h' : Comes z r' b) {c : A} (hc : b * c = 1) : Comes z (r / r') (a * c) := by
  obtain ⟨p, q, hq, hr, ha⟩ := h
  obtain ⟨p', q', hq', hr', hb⟩ := h'
  have up : IsUnit (aeval z p') := hb ▸ (IsUnit.of_mul_eq_one c hc).mul hq'
  have r0 : r' ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)] at hr'
    simp [hr'] at up
  refine ⟨p * q', q * p', by rw [map_mul]; exact hq.mul up, ?_, ?_⟩
  · simp only [map_mul, ← hr, ← hr']; field_simp
  · simp only [map_mul, ← ha, ← hb]; linear_combination a * aeval z q * aeval z q' * hc

theorem over (r : RatFunc K) : r * algebraMap K[X] (RatFunc K) r.denom = algebraMap K[X] (RatFunc K) r.num :=
  ((div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))).1 (RatFunc.num_div_denom r)).symm

/-- It comes to something exactly where what is below it, in lowest terms, can be undone. -/
theorem comes_iff [Nontrivial A] : (∃ a, Comes z r a) ↔ IsUnit (aeval z r.denom) := by
  constructor
  · rintro ⟨a, p, q, hq, hr, -⟩
    have q0 : q ≠ 0 := by rintro rfl; simp at hq
    refine isUnit_of_dvd_unit (map_dvd (aeval z) ((RatFunc.denom_dvd q0).2 ⟨p, ?_⟩)) hq
    rw [← hr, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero q0)]
  · intro h
    obtain ⟨c, hc⟩ := h.exists_left_inv
    refine ⟨aeval z r.num * c, r.num, r.denom, h, ?_, by rw [mul_assoc, hc, mul_one]⟩
    exact over r

theorem Comes.num [Nontrivial A] (h : Comes z r a) : a * aeval z r.denom = aeval z r.num := by
  have u := comes_iff.1 ⟨a, h⟩
  obtain ⟨c, hc⟩ := u.exists_left_inv
  have : Comes z r (aeval z r.num * c) := by
    refine ⟨r.num, r.denom, u, ?_, by rw [mul_assoc, hc, mul_one]⟩
    exact over r
  rw [h.unique this, mul_assoc, hc, mul_one]

/-- A line of the loop, at a place where the lines it mentions are known, and where what it divides by can be undone: one value fits, and it is what the
fraction comes to. -/
theorem line [Nontrivial A] [CharZero A] {i : ℕ} (hi : Followed e i) {u : ℕ → RatFunc K} {w : ℕ → A} (at' : ∀ j ∈ (e i).mentions, Comes z (u j) (w j))
    (whole : ∀ n ∈ (e i).mentions, ∀ k : ℤ, e n = .whole k → w n = k) (sound : ∀ t s, e i = .completed .polarize t s → IsUnit (w s)) :
    ∃ c, Comes z (follow e i u) c ∧ ∀ a, (e i).Holds w a ↔ a = c := by
  unfold Followed at hi
  unfold follow
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at hi whole at' <;>
    simp only [Entry.Holds]
  · exact hi.elim
  · exact ⟨n, comes_whole n, fun a => Iff.rfl⟩
  · exact ⟨_, (at' l (by simp [Entry.mentions])).add (at' r (by simp [Entry.mentions])), fun a => Iff.rfl⟩
  · exact ⟨_, (at' l (by simp [Entry.mentions])).mul (at' r (by simp [Entry.mentions])), fun a => Iff.rfl⟩
  · exact ⟨_, (at' t (by simp [Entry.mentions])).sub (at' s (by simp [Entry.mentions])), fun a => eq_sub_iff_add_eq.symm⟩
  · obtain ⟨c, hc⟩ := (sound t s hE).exists_right_inv
    refine ⟨_, (at' t (by simp [Entry.mentions])).div (at' s (by simp [Entry.mentions])) hc, fun a => ⟨fun h => ?_, ?_⟩⟩
    · rw [← h, mul_assoc, hc, mul_one]
    · rintro rfl; rw [mul_assoc, mul_comm c, hc, mul_one]
  · exact ⟨_, (at' n (by simp [Entry.mentions])).mul (at' y (by simp [Entry.mentions])), fun a => Iff.rfl⟩
  · obtain ⟨k, hk⟩ := hi
    have wn : w n = k := by simpa using whole n (by simp [Entry.mentions]) k hk
    simp only [hk, Int.toNat_natCast]
    refine ⟨_, (at' y (by simp [Entry.mentions])).pow k, fun a => ⟨?_, fun h => ⟨k, .inl ⟨wn, h⟩⟩⟩⟩
    rintro ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [h2, Nat.cast_injective (wn.symm.trans h1)]
    · have : ((k + m : ℕ) : A) = 0 := by push_cast; rw [← wn, h1]; ring
      have := Nat.cast_eq_zero.1 this
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
      simpa using h2
  · exact hi.elim
  · exact ⟨_, at' d (by simp [Entry.mentions]), fun a => Iff.rfl⟩

end Place

/-! ## Where a loop fits -/

/-- A fit of the whole book, with the old lines as they were, in which everything the loop divides by can be undone. -/
structure Sound {A : Type*} [CommRing A] [Algebra K A] (e : Book ℕ) (L : Set ℕ) (v : ℕ → K) (w : ℕ → A) : Prop where
  fits : Fits e Set.univ w
  old : ∀ i ∉ L, w i = algebraMap K A (v i)
  undone : ∀ i ∈ L, ∀ t s, e i = .completed .polarize t s → IsUnit (w s)

omit [Field K] in
/-- **In a field a fit is sound, or asks for `0/0` somewhere in the loop.** -/
theorem sound_or_zero_over_zero {F : Type*} [Field F] {w : ℕ → F} (hw : Fits e Set.univ w) :
    (∀ i ∈ L, ∀ t s, e i = .completed .polarize t s → IsUnit (w s)) ∨ ∃ i ∈ L, ∃ t s, e i = .completed .polarize t s ∧ w t = 0 ∧ w s = 0 := by
  by_contra c
  push Not at c
  obtain ⟨⟨i, hi, t, s, hE, hs⟩, h⟩ := c
  have s0 : w s = 0 := by simpa using hs
  have a := hw i trivial
  rw [hE] at a
  change w i * w s = w t at a
  exact h i hi t s hE (by rw [← a, s0, mul_zero]) s0

/-- What is missing after going round: the top of what `x` comes back as, less `x`. -/
noncomputable def lacks (u : ℕ → RatFunc K) (d : ℕ) : K[X] := (u d - RatFunc.X).num

/-- What a line divides by, if it does. -/
noncomputable def under (e : Book ℕ) (u : ℕ → RatFunc K) (i : ℕ) : K[X] :=
  match e i with
  | .completed .polarize _ s => (u s).num
  | _ => 1

/-- **The bar**: all that must not be `0`. It is everything the loop divides by, and what is below each line. -/
noncomputable def bar (h : Round e x d L) (u : ℕ → RatFunc K) : K[X] := ∏ i ∈ h.finite.toFinset, (u i).denom * under e u i

section Fit
variable {A : Type*} [CommRing A] [Algebra K A] [Nontrivial A] [CharZero A]

/-- In a sound fit every line is what its fraction comes to. -/
theorem sound_comes (h : Round e x d L) {u : ℕ → RatFunc K} (hu : Follows e x L v u) {w : ℕ → A} (hw : Sound e L v w) (i : ℕ) :
    Comes (w x) (u i) (w i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i ∈ L
    swap
    · rw [hu.old i hi, hw.old i hi]; exact comes_const _
    by_cases hx : i = x
    · rw [hx, hu.self]; exact comes_self
    obtain ⟨c, hc, one⟩ := line (h.followed i hi hx) (u := u) (w := w) (z := w x) (fun j hj => by
      rcases h.before i hi hx j hj with o | o | o
      · rw [hu.old j o, hw.old j o]; exact comes_const _
      · rw [o, hu.self]; exact comes_self
      · exact ih j o) (fun n _ k hk => by have := hw.fits n trivial; rwa [hk] at this) (hw.undone i hi)
    rw [hu.goes i hi hx, (one _).1 (hw.fits i trivial)]
    exact hc

/-- **Where a loop fits**: soundly, with `x` at `z`, exactly when the bar can be undone there and what is missing is `0`. -/
theorem sound_iff (h : Round e x d L) (hv : Fits e Lᶜ v) {u : ℕ → RatFunc K} (hu : Follows e x L v u) (z : A) :
    (∃ w : ℕ → A, Sound e L v w ∧ w x = z) ↔ IsUnit (aeval z (bar h u)) ∧ aeval z (lacks u d) = 0 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have at' := sound_comes h hu hw
    constructor
    · rw [bar, map_prod]
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => ?_
      have hi : i ∈ L := h.finite.mem_toFinset.1 hi
      rw [map_mul]
      refine (comes_iff.1 ⟨_, at' i⟩).mul ?_
      unfold under
      split
      · rename_i t s hE
        rw [← (at' s).num]
        exact (hw.undone i hi t s hE).mul (comes_iff.1 ⟨_, at' s⟩)
      · simp
    · have a := hw.fits x trivial
      rw [h.loops] at a
      have b := ((at' d).sub comes_self).num
      rw [← show w x = w d from a, sub_self, zero_mul] at b
      exact b.symm
  · rintro ⟨hb, hm⟩
    have part : ∀ i ∈ L, IsUnit (aeval z (u i).denom) ∧ IsUnit (aeval z (under e u i)) := by
      intro i hi
      have := isUnit_of_dvd_unit (map_dvd (aeval z) (Finset.dvd_prod_of_mem (fun i => (u i).denom * under e u i) (h.finite.mem_toFinset.2 hi))) hb
      rw [map_mul] at this
      exact IsUnit.mul_iff.1 this
    have ex : ∀ i, ∃ a, Comes z (u i) a := by
      intro i
      by_cases hi : i ∈ L
      · exact comes_iff.2 (part i hi).1
      · rw [hu.old i hi]; exact ⟨_, comes_const _⟩
    choose w hw using ex
    have wx : w x = z := (hw x).unique (by rw [hu.self]; exact comes_self)
    have wo : ∀ i ∉ L, w i = algebraMap K A (v i) := fun i hi => (hw i).unique (by rw [hu.old i hi]; exact comes_const _)
    have und : ∀ i ∈ L, ∀ t s, e i = .completed .polarize t s → IsUnit (w s) := by
      intro i hi t s hE
      have := (part i hi).2
      rw [under, hE] at this
      simp only at this
      rw [← (hw s).num] at this
      exact (IsUnit.mul_iff.1 this).1
    have old : ∀ i ∉ L, (e i).Holds w (w i) := by
      intro i hi
      rw [wo i hi]
      exact (Entry.holds_congr (fun j hj => wo j (h.apart i hi j hj)) _).2 (Entry.holds_hom (algebraMap K A) (hv i hi))
    refine ⟨w, ⟨fun i _ => ?_, wo, und⟩, wx⟩
    by_cases hi : i ∈ L
    swap
    · exact old i hi
    by_cases hx : i = x
    · subst hx
      rw [h.loops]
      change w i = w d
      have c := (hw d).sub (comes_self (K := K) (z := z))
      have n := c.num
      change _ = aeval z (lacks u d) at n
      rw [hm] at n
      rw [wx]
      exact (sub_eq_zero.1 ((comes_iff.1 ⟨_, c⟩).mul_left_eq_zero.1 n)).symm
    · obtain ⟨c, hc, one⟩ := line (h.followed i hi hx) (u := u) (w := w) (z := z) (fun j _ => hw j) (fun n _ k hk => by
        by_cases hn : n ∈ L
        · have nx : n ≠ x := by rintro rfl; rw [h.loops] at hk; cases hk
          have := hw n
          rw [hu.goes n hn nx, follow, hk] at this
          exact this.unique (comes_whole k)
        · have := old n hn; rwa [hk] at this) (und i hi)
      refine (one _).2 ((hw i).unique ?_)
      rw [hu.goes i hi hx]; exact hc

end Fit

/-! ## Taking out what must not be zero -/

/-- **Take out of `f` all it shares with `s`.** What is left shares nothing with `s`, and what was taken out divides a power of `s`. -/
theorem strip (f s : K[X]) (f0 : f ≠ 0) : ∃ h g : K[X], ∃ n : ℕ, f = h * g ∧ IsCoprime h s ∧ g ∣ s ^ n := by
  classical
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
    by_cases c : IsCoprime f s
    · exact ⟨f, 1, 0, (mul_one f).symm, c, one_dvd _⟩
    obtain ⟨f', hf⟩ := EuclideanDomain.gcd_dvd_left f s
    set p := EuclideanDomain.gcd f s
    have pu : ¬ IsUnit p := fun h => c (EuclideanDomain.gcd_isUnit_iff.1 h)
    have p0 : p ≠ 0 := by rintro h; rw [h, zero_mul] at hf; exact f0 hf
    have f0' : f' ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact f0 hf
    have deg : f'.natDegree < m := by
      have := natDegree_mul p0 f0'
      rw [← hf, hn] at this
      have : 0 < p.natDegree := Nat.pos_of_ne_zero fun h => pu (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree p0, h]; rfl))
      omega
    obtain ⟨h, g, n, h1, h2, h3⟩ := ih _ deg f' f0' rfl
    refine ⟨h, p * g, n + 1, by rw [hf, h1]; ring, h2, ?_⟩
    rw [pow_succ']
    exact mul_dvd_mul (EuclideanDomain.gcd_dvd_right f s) h3

/-- Numbers with room for a field that counts without end count without end too. -/
theorem counts_on [CharZero K] (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A] : CharZero A :=
  ⟨fun a b hab => Nat.cast_injective (R := K) ((algebraMap K A).injective (by simpa using hab))⟩

/-- Wherever the loop fits soundly, what is left is zero. -/
theorem left_zero [CharZero K] (h : Round e x d L) (hv : Fits e Lᶜ v) {u : ℕ → RatFunc K} (hu : Follows e x L v u) {f g : K[X]} {n : ℕ}
    (hf : lacks u d = f * g) (hg : g ∣ bar h u ^ n) (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A] {w : ℕ → A} (hw : Sound e L v w) :
    aeval (w x) f = 0 := by
  have := counts_on (K := K) A
  obtain ⟨a, b⟩ := (sound_iff h hv hu (w x)).1 ⟨w, hw, rfl⟩
  have gu : IsUnit (aeval (w x) g) := isUnit_of_dvd_unit (map_dvd (aeval (w x)) hg) (by rw [map_pow]; exact a.pow n)
  rw [hf, map_mul] at b
  exact gu.mul_left_eq_zero.1 b

/-- **Every single loop has an answer.** Take a book that fits outside a loop of sums, products, differences, divisions and whole powers, over the
fractions or any field that has them. One of three things is so.

1. Nothing is missing. Then `x` can be any number at which the bar is not `0`, and the bar is `0` at only so many.
2. Nothing fits soundly, in these numbers or any larger ones.
3. Something `f` is left that can be kept. In the numbers with one new value the whole book fits soundly, and lines outside the loop keep their values
  and stay apart. If `f` has degree two or more, `x` is none of the old numbers. And it says no more than the loop: it maps onto every sound fit. -/
theorem divided_cases [CharZero K] (h : Round e x d L) (hv : Fits e Lᶜ v) {u : ℕ → RatFunc K} (hu : Follows e x L v u) :
    (bar h u ≠ 0 ∧ ∀ c : K, (bar h u).eval c ≠ 0 → ∃ w : ℕ → K, Sound e L v w ∧ w x = c) ∨
    (∀ (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A], ¬ ∃ w : ℕ → A, Sound e L v w) ∨
    ∃ f : K[X], f ∣ lacks u d ∧ 0 < f.natDegree ∧ Function.Injective (AdjoinRoot.of f) ∧
      ∃ w : ℕ → AdjoinRoot f, Sound e L v w ∧ w x = AdjoinRoot.root f ∧ (2 ≤ f.natDegree → ∀ k, w x ≠ AdjoinRoot.of f k) ∧
        ∀ (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A] (w' : ℕ → A), Sound e L v w' →
          ∃ g : AdjoinRoot f →ₐ[K] A, ∀ i, g (w i) = w' i := by
  by_cases f0 : lacks u d = 0
  · by_cases s0 : bar h u = 0
    · refine .inr (.inl ?_)
      rintro A _ _ _ ⟨w, hw⟩
      have := counts_on (K := K) A
      have := ((sound_iff h hv hu (w x)).1 ⟨w, hw, rfl⟩).1
      simp [s0] at this
    · refine .inl ⟨s0, fun c hc => (sound_iff h hv hu c).2 ⟨?_, by simp [f0]⟩⟩
      rw [coe_aeval_eq_eval]; exact hc.isUnit
  · obtain ⟨f, g, n, hf, cop, hg⟩ := strip (lacks u d) (bar h u) f0
    have ff : f ≠ 0 := by rintro rfl; rw [zero_mul] at hf; exact f0 hf
    rcases Nat.eq_zero_or_pos f.natDegree with deg | deg
    · refine .inr (.inl ?_)
      rintro A _ _ _ ⟨w, hw⟩
      obtain ⟨c, hc⟩ := natDegree_eq_zero.1 deg
      have := left_zero h hv hu hf hg A hw
      rw [← hc, aeval_C, map_eq_zero] at this
      exact ff (by rw [← hc, this, C_0])
    · refine .inr (.inr ⟨f, hf ▸ dvd_mul_right f g, deg, ?_⟩)
      have lead : IsUnit f.leadingCoeff := (leadingCoeff_ne_zero.2 ff).isUnit
      have inj : Function.Injective (AdjoinRoot.of f) := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        by_contra a0
        rw [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at ha
        exact too_small lead (C_ne_zero.2 a0) (by rwa [natDegree_C]) ha
      have : Nontrivial (AdjoinRoot f) := inj.nontrivial
      have := counts_on (K := K) (AdjoinRoot f)
      obtain ⟨w, hw, wx⟩ := (sound_iff h hv hu (AdjoinRoot.root f)).2 ⟨by
        rw [AdjoinRoot.aeval_eq]; exact (undone_iff f _).2 cop.symm, by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, hf]; exact dvd_mul_right f g⟩
      refine ⟨inj, w, hw, wx, fun two k hk => ?_, fun A _ _ _ w' hw' => ?_⟩
      · rw [wx, ← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk] at hk
        exact too_small lead (X_sub_C_ne_zero k) (by rw [natDegree_X_sub_C]; omega) hk
      · have := counts_on (K := K) A
        let m : AdjoinRoot f →ₐ[K] A := AdjoinRoot.liftAlgHom f (Algebra.ofId K A) (w' x) (left_zero h hv hu hf hg A hw')
        have mr : m (w x) = w' x := by rw [wx]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
        refine ⟨m, fun i => ?_⟩
        obtain ⟨p, q, hq, hr, ha⟩ := sound_comes h hu hw i
        refine Comes.unique (z := w' x) (r := u i) ⟨p, q, ?_, hr, ?_⟩ (sound_comes h hu hw' i)
        · rw [← mr, aeval_algHom_apply]; exact hq.map m
        · rw [← mr, aeval_algHom_apply, aeval_algHom_apply, ← map_mul, ha]

/-! ## One where nothing fits, though clearing the divisions gives a zero -/

/-- `x = 1/(1/(2 * x))`, on the lines `0` to `5`. -/
def turnedOver : Book ℕ
  | 0 => .defined 5
  | 1 => .whole 2
  | 2 => .closed .polarize 1 0
  | 3 => .whole 1
  | 4 => .completed .polarize 3 2
  | 5 => .completed .polarize 3 4
  | _ => .blank

/-- **Clearing it gives `x = 0`, and that divides by `0` inside.** Nothing fits, in any numbers at all. -/
theorem turnedOver_nothing (A : Type*) [CommRing A] [Nontrivial A] : ¬ ∃ w : ℕ → A, Fits turnedOver Set.univ w := by
  rintro ⟨w, hw⟩
  have h0 : w 0 = w 5 := hw 0 trivial
  have h1 : w 1 = ((2 : ℤ) : A) := hw 1 trivial
  have h2 : w 2 = w 1 * w 0 := hw 2 trivial
  have h3 : w 3 = ((1 : ℤ) : A) := hw 3 trivial
  have h4 : w 4 * w 2 = w 3 := hw 4 trivial
  have h5 : w 5 * w 4 = w 3 := hw 5 trivial
  push_cast at h1 h3
  refine one_ne_zero (α := A) ?_
  rw [h2, h1, h3, h0] at h4
  rw [h3] at h5
  linear_combination h4 - 2 * h5

end Distinctions.Ledger.Divided
