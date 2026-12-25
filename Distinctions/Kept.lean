import Distinctions.Opened
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Keeping a loop as a value

An unknown may be defined by lines that mention it, as in `x = x^5 - 1`. Follow the loop round and it says what `x` comes back as, a
polynomial in `x`. What is missing, that polynomial less `x`, is all the loop says. `Opened.lean` keeps such a loop when it has two sides. Here it
may have any number.

* **A loop can be read** (`loop_reads`), and what it says is all there is to know (`determined`).
* **It can be kept, and disturbs nothing**, if its highest power has a number in front that can be undone (`loop_kept`). Every other line keeps its
  value and lines that differed still differ. With a square or more in it, `x` is none of the old values.
* **Two lines are the same exactly when the loop divides their difference** (`same_iff`), so it can be told by one division with remainder.
* **It says no more than the loop does** (`kept_least`).
* **Over a field there are three cases and no others** (`loop_cases`): anything fits, nothing ever will, or it can be kept.
* **When something can be divided by what a loop makes** (`divides_iff`, `undone_iff`).
-/

namespace Distinctions.Ledger

open Polynomial

/-! ## Reading a loop -/

/-- A line inside a loop that can be followed: anything but division and opened pairs. A power has to be a whole number, written as one. -/
def Plain (e : Book ℕ) (i : ℕ) : Prop :=
  match e i with
  | .blank => False
  | .completed .polarize _ _ => False
  | .opened _ _ _ => False
  | .acted .polarize n _ => ∃ k : ℕ, e n = .whole k
  | _ => True

/-- The lines `L` go round once, through `x`, which is defined as `d`. The rest of the book does not mention them. -/
structure Loop (e : Book ℕ) (x d : ℕ) (L : Set ℕ) : Prop where
  here : x ∈ L
  loops : e x = .defined d
  apart : ∀ i ∉ L, ∀ j ∈ (e i).mentions, j ∉ L
  plain : ∀ i ∈ L, i ≠ x → Plain e i
  before : ∀ i ∈ L, i ≠ x → ∀ j ∈ (e i).mentions, j ∉ L ∨ j = x ∨ j < i

/-- A reading of a loop: every line in it as a polynomial in `x`, and every other line as the number it was. -/
structure Reads {K : Type*} [CommRing K] (e : Book ℕ) (x : ℕ) (L : Set ℕ) (v : ℕ → K) (u : ℕ → K[X]) : Prop where
  self : u x = X
  old : ∀ i ∉ L, u i = C (v i)
  fits : ∀ i ∈ L, i ≠ x → (e i).Holds u (u i)

/-- What to write on a line, given the others. -/
def work {A : Type*} [CommRing A] (e : Book ℕ) (i : ℕ) (u : ℕ → A) : A :=
  match e i with
  | .whole n => n
  | .closed .split l r => u l + u r
  | .closed .polarize l r => u l * u r
  | .completed .split t s => u t - u s
  | .acted .split n y => u n * u y
  | .acted .polarize n y => match e n with
    | .whole k => u y ^ k.toNat
    | _ => 0
  | .defined d => u d
  | _ => 0

theorem work_congr {A : Type*} [CommRing A] {e : Book ℕ} {i : ℕ} {u w : ℕ → A} (h : ∀ j ∈ (e i).mentions, u j = w j) :
    work e i u = work e i w := by
  unfold work
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at h <;>
    simp_all [Entry.mentions]

theorem work_holds {A : Type*} [CommRing A] {e : Book ℕ} {i : ℕ} (hi : Plain e i) {u : ℕ → A}
    (whole : ∀ n ∈ (e i).mentions, ∀ k : ℤ, e n = .whole k → u n = k) : (e i).Holds u (work e i u) := by
  unfold Plain at hi
  unfold work
  rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at hi whole <;>
    simp only [Entry.Holds, sub_add_cancel]
  · exact hi.elim
  · obtain ⟨k, hk⟩ := hi
    have := whole n (by simp [Entry.mentions]) k hk
    simp only [hk, Int.toNat_natCast]
    exact ⟨k, .inl ⟨by simpa using this, rfl⟩⟩
  · exact hi.elim

variable {K : Type*} {e : Book ℕ} {x d : ℕ} {L : Set ℕ} {v : ℕ → K}

/-- **A loop can be read.** Follow it round once, and every line in it is a polynomial in `x`. -/
theorem loop_reads [CommRing K] (h : Loop e x d L) (hv : Fits e Lᶜ v) : ∃ u : ℕ → K[X], Reads e x L v u := by
  classical
  let step : ∀ i : ℕ, (∀ j, j < i → K[X]) → K[X] := fun i ih =>
    if i ∈ L then if i = x then X else work e i fun j => if hj : j < i then ih j hj else if j = x then X else C (v j)
    else C (v i)
  let u : ℕ → K[X] := (wellFounded_lt (α := ℕ)).fix step
  have eq : ∀ i, u i = step i fun j _ => u j := fun i => (wellFounded_lt (α := ℕ)).fix_eq step i
  have ux : u x = X := by rw [eq]; simp [step, h.here]
  have uo : ∀ i ∉ L, u i = C (v i) := fun i hi => by rw [eq]; simp [step, hi]
  have uw : ∀ i ∈ L, i ≠ x → u i = work e i u := by
    intro i hi hx
    rw [eq]
    simp only [step, if_pos hi, if_neg hx]
    refine work_congr fun j hj => ?_
    by_cases lt : j < i
    · simp [lt]
    · rcases h.before i hi hx j hj with o | o | o
      · have : j ≠ x := fun e => o (e ▸ h.here)
        simp [lt, this, uo j o]
      · subst o; simp [lt, ux]
      · exact absurd o lt
  refine ⟨u, ux, uo, fun i hi hx => ?_⟩
  rw [uw i hi hx]
  refine work_holds (h.plain i hi hx) fun n _ k hk => ?_
  by_cases hn : n ∈ L
  · have nx : n ≠ x := by rintro rfl; rw [h.loops] at hk; cases hk
    rw [uw n hn nx, work, hk]
  · have : v n = k := by have := hv n hn; rwa [hk] at this
    rw [uo n hn, this, map_intCast]

/-- What is missing after going round: what `x` comes back as, less `x`. -/
noncomputable def missing [CommRing K] (u : ℕ → K[X]) (d : ℕ) : K[X] := u d - X

/-- **What a loop says is all there is.** Wherever it fits, in any numbers that count without end, each line in it is what was read, worked out at
the value of `x`. -/
theorem determined [CommRing K] (h : Loop e x d L) {u : ℕ → K[X]} (hu : Reads e x L v u) {A : Type*} [CommRing A] [CharZero A] [Algebra K A]
    {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) (i : ℕ) : w i = aeval (w x) (u i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i ∈ L
    swap
    · rw [hu.old i hi, aeval_C, old i hi]
    by_cases hx : i = x
    · rw [hx, hu.self, aeval_X]
    have at' : ∀ j ∈ (e i).mentions, w j = aeval (w x) (u j) := by
      intro j hj
      rcases h.before i hi hx j hj with o | o | o
      · rw [hu.old j o, aeval_C, old j o]
      · rw [o, hu.self, aeval_X]
      · exact ih j o
    have pl := h.plain i hi hx
    have a := hw i trivial
    have b : (e i).Holds w (aeval (w x) (u i)) :=
      (Entry.holds_congr at' _).2 (Entry.holds_hom (aeval (w x) : K[X] →ₐ[K] A).toRingHom (hu.fits i hi hx))
    generalize aeval (w x) (u i) = z at b
    unfold Plain at pl
    rcases hE : e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> rw [hE] at a b pl <;>
      simp only [Entry.Holds] at a b
    · exact pl.elim
    · exact a.trans b.symm
    · exact a.trans b.symm
    · exact a.trans b.symm
    · exact add_right_cancel (a.trans b.symm)
    · exact pl.elim
    · exact a.trans b.symm
    · obtain ⟨k, hk⟩ := a
      obtain ⟨m, hm⟩ := b
      have zero : ∀ k m : ℕ, (k : A) = -m → k = 0 ∧ m = 0 := fun k m h => by
        have : ((k + m : ℕ) : A) = 0 := by push_cast; rw [h]; ring
        have := Nat.cast_eq_zero.1 this
        omega
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · rw [k2, m2, Nat.cast_injective (k1.symm.trans m1)]
      · obtain ⟨rfl, rfl⟩ := zero k m (k1.symm.trans m1)
        simpa [k2] using m2.symm
      · obtain ⟨rfl, rfl⟩ := zero m k (m1.symm.trans k1)
        simpa [m2] using k2
      · have := Nat.cast_injective (neg_injective (k1.symm.trans m1))
        subst this
        calc w i = w i * (z * w y ^ k) := by rw [m2, mul_one]
          _ = z * (w i * w y ^ k) := by ring
          _ = z := by rw [k2, mul_one]
    · exact pl.elim
    · exact a.trans b.symm

/-- So `x` is a zero of what is missing. -/
theorem determined_zero [CommRing K] (h : Loop e x d L) {u : ℕ → K[X]} (hu : Reads e x L v u) {A : Type*} [CommRing A] [CharZero A] [Algebra K A]
    {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) : aeval (w x) (missing u d) = 0 := by
  have a := hw x trivial
  rw [h.loops] at a
  rw [missing, map_sub, aeval_X, ← determined h hu hw old d]
  exact sub_eq_zero.2 a.symm

/-! ## Keeping it -/

/-- Any place where what is missing is zero fits the whole book. -/
theorem fits_at [CommRing K] (h : Loop e x d L) (hv : Fits e Lᶜ v) {u : ℕ → K[X]} (hu : Reads e x L v u) {A : Type*} [CommRing A]
    (f : K[X] →+* A) (hf : f (missing u d) = 0) : Fits e Set.univ fun i => f (u i) := by
  intro i _
  by_cases hi : i ∈ L
  · by_cases hx : i = x
    · subst hx
      rw [h.loops]
      change f (u i) = f (u d)
      rw [missing, map_sub, sub_eq_zero] at hf
      rw [hu.self, hf]
    · exact Entry.holds_hom f (hu.fits i hi hx)
  · have a := Entry.holds_hom (f.comp C) (hv i hi)
    change (e i).Holds (fun i => f (u i)) (f (u i))
    rw [hu.old i hi]
    exact (Entry.holds_congr (fun j hj => by simp [hu.old j (h.apart i hi j hj)]) _).2 a

/-- What is smaller than `f` is not made of `f`, if the highest power of `f` has something in front that can be undone. -/
theorem too_small [CommRing K] {f g : K[X]} (lead : IsUnit f.leadingCoeff) (g0 : g ≠ 0) (lt : g.natDegree < f.natDegree) : ¬ f ∣ g := by
  obtain ⟨a, ha⟩ := lead
  have mo : (C (↑a⁻¹ : K) * f).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← ha, Units.inv_mul])
  have same : f = C (a : K) * (C (↑a⁻¹ : K) * f) := by rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  have deg : f.natDegree ≤ (C (↑a⁻¹ : K) * f).natDegree := by
    conv_lhs => rw [same]
    exact natDegree_C_mul_le _ _
  exact fun h => mo.not_dvd_of_natDegree_lt g0 (lt.trans_le deg) ((Dvd.intro_left _ same.symm).trans h)

/-- **A loop of any degree can be kept, and disturbs nothing.** Take any book that fits outside the loop, over any numbers. If what is missing has a
power of `x` in it, and its highest power has a number in front that can be undone, then in the numbers with one new value the whole book fits.
Every other line has the value it had, and lines that differed still differ. If the power is a square or higher, `x` is not a value there was.

What comes out is again numbers where `1` is not `0`, so another loop can be kept on top of it. -/
theorem loop_kept [CommRing K] [Nontrivial K] (h : Loop e x d L) (hv : Fits e Lᶜ v) {u : ℕ → K[X]} (hu : Reads e x L v u)
    (lead : IsUnit (missing u d).leadingCoeff) (deg : 0 < (missing u d).natDegree) :
    let w : ℕ → AdjoinRoot (missing u d) := fun i => AdjoinRoot.mk _ (u i)
    Fits e Set.univ w ∧ (∀ i ∉ L, w i = AdjoinRoot.of _ (v i)) ∧ Function.Injective (AdjoinRoot.of (missing u d)) ∧
      Nontrivial (AdjoinRoot (missing u d)) ∧ (2 ≤ (missing u d).natDegree → ∀ k, w x ≠ AdjoinRoot.of _ k) := by
  intro w
  have inj : Function.Injective (AdjoinRoot.of (missing u d)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra a0
    rw [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at ha
    exact too_small lead (C_ne_zero.2 a0) (by rwa [natDegree_C]) ha
  refine ⟨fits_at h hv hu _ AdjoinRoot.mk_self, fun i hi => ?_, inj, inj.nontrivial, fun two k hk => ?_⟩
  · simp only [w]; rw [hu.old i hi, AdjoinRoot.mk_C]
  · simp only [w] at hk
    rw [hu.self, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk] at hk
    exact too_small lead (X_sub_C_ne_zero k) (by rw [natDegree_X_sub_C]; omega) hk

/-- **Two lines are the same exactly when what is missing divides their difference.** -/
theorem same_iff [CommRing K] (u : ℕ → K[X]) (d i j : ℕ) :
    AdjoinRoot.mk (missing u d) (u i) = AdjoinRoot.mk (missing u d) (u j) ↔ missing u d ∣ u i - u j := AdjoinRoot.mk_eq_mk

/-- **What is kept says no more than the loop.** Wherever the book fits, with the old lines as they were, the kept values map onto the values there. So
what is the same for the kept loop is the same for everything that fits it. -/
theorem kept_least [CommRing K] (h : Loop e x d L) {u : ℕ → K[X]} (hu : Reads e x L v u) {A : Type*} [CommRing A] [CharZero A] [Algebra K A]
    {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) :
    ∃ f : AdjoinRoot (missing u d) →+* A, ∀ i, f (AdjoinRoot.mk _ (u i)) = w i := by
  have z := determined_zero h hu hw old
  rw [aeval_def] at z
  refine ⟨AdjoinRoot.lift (algebraMap K A) (w x) z, fun i => ?_⟩
  rw [AdjoinRoot.lift_mk, determined h hu hw old i, aeval_def]

/-! ## All the cases -/

/-- **Over a field a loop is one of three things.** Either nothing is missing, and `x` can be anything. Or what is missing is a number, and then nothing
fits, now or in any larger numbers. Or it can be kept. -/
theorem loop_cases [Field K] [CharZero K] (h : Loop e x d L) (hv : Fits e Lᶜ v) {u : ℕ → K[X]} (hu : Reads e x L v u) :
    (missing u d = 0 ∧ ∀ c : K, ∃ w : ℕ → K, Fits e Set.univ w ∧ (∀ i ∉ L, w i = v i) ∧ w x = c) ∨
    ((∃ c ≠ 0, missing u d = C c) ∧ ∀ (A : Type*) [CommRing A] [Nontrivial A] [Algebra K A],
      ¬ ∃ w : ℕ → A, Fits e Set.univ w ∧ ∀ i ∉ L, w i = algebraMap K A (v i)) ∨
    (0 < (missing u d).natDegree ∧ IsUnit (missing u d).leadingCoeff) := by
  rcases Nat.eq_zero_or_pos (missing u d).natDegree with deg | deg
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 deg
    by_cases c0 : c = 0
    · refine .inl ⟨by rw [← hc, c0, C_0], fun a => ⟨_, fits_at h hv hu (evalRingHom a) (by rw [← hc, c0, C_0, map_zero]), fun i hi => ?_, ?_⟩⟩
      · simp [hu.old i hi]
      · simp [hu.self]
    · refine .inr (.inl ⟨⟨c, c0, hc.symm⟩, ?_⟩)
      rintro A _ _ _ ⟨w, hw, old⟩
      have : CharZero A := ⟨fun a b hab =>
        Nat.cast_injective (R := K) ((algebraMap K A).injective (by simpa using hab))⟩
      have z := determined_zero h hu hw old
      rw [← hc, aeval_C, map_eq_zero] at z
      exact c0 z
  · refine .inr (.inr ⟨deg, (leadingCoeff_ne_zero.2 ?_).isUnit⟩)
    rintro h0
    simp [h0] at deg

/-! ## Dividing by what a loop makes -/

/-- **When something can be divided by what a loop makes**: whatever the side shares with the loop has to be in the total too. -/
theorem divides_iff [Field K] [DecidableEq K] (f s t : K[X]) :
    (∃ y : AdjoinRoot f, y * AdjoinRoot.mk f s = AdjoinRoot.mk f t) ↔ EuclideanDomain.gcd s f ∣ t := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hy
    have a : EuclideanDomain.gcd s f ∣ y * s := (EuclideanDomain.gcd_dvd_left s f).mul_left y
    exact (dvd_sub_right a).1 ((EuclideanDomain.gcd_dvd_right s f).trans hy)
  · rintro ⟨c, rfl⟩
    refine ⟨AdjoinRoot.mk f (EuclideanDomain.gcdA s f * c), ?_⟩
    rw [← map_mul, AdjoinRoot.mk_eq_mk]
    refine ⟨-(EuclideanDomain.gcdB s f * c), ?_⟩
    linear_combination (-c) * EuclideanDomain.gcd_eq_gcd_ab s f

/-- **What a loop makes can be undone exactly when it shares nothing with the loop.** So if a loop comes apart into factors, each factor is a value
that is not `0` and cannot be divided by. -/
theorem undone_iff [Field K] (f s : K[X]) : IsUnit (AdjoinRoot.mk f s) ↔ IsCoprime s f := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_left_inv
    obtain ⟨y, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, ← map_one (AdjoinRoot.mk f), AdjoinRoot.mk_eq_mk] at hy
    obtain ⟨c, hc⟩ := hy
    exact ⟨y, -c, by linear_combination hc⟩
  · rintro ⟨a, b, h⟩
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk f a) ?_
    rw [← map_mul, ← map_one (AdjoinRoot.mk f), AdjoinRoot.mk_eq_mk]
    exact ⟨-b, by linear_combination h⟩

/-! ## One that has no roots to write -/

/-- `x = x^5 - 1`, on the lines `0` to `4`. -/
def fifth : Book ℕ
  | 0 => .defined 4
  | 1 => .whole 5
  | 2 => .acted .polarize 1 0
  | 3 => .whole 1
  | 4 => .completed .split 2 3
  | _ => .blank

theorem fifth_loop : Loop fifth 0 4 (Set.Iic 4) where
  here := by simp
  loops := rfl
  apart i hi j hj := by
    simp only [Set.mem_Iic, not_le] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [show 4 + k + 1 = k + 5 by ring] at hj
    simp [fifth, Entry.mentions] at hj
  plain i hi hx := by
    simp only [Set.mem_Iic] at hi
    interval_cases i <;> first | exact absurd rfl hx | exact ⟨5, rfl⟩ | trivial
  before i hi hx j hj := by
    simp only [Set.mem_Iic] at hi
    interval_cases i <;> simp_all [fifth, Entry.mentions]
    all_goals omega

/-- **`x = x^5 - 1` can be kept**: in some numbers that hold all the fractions, apart from each other, the book fits, and `x` is not a fraction. -/
theorem fifth_kept : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (w : ℕ → A), Function.Injective (algebraMap ℚ A) ∧
    Fits fifth Set.univ w ∧ w 0 = w 0 ^ 5 - 1 ∧ ∀ k : ℚ, w 0 ≠ algebraMap ℚ A k := by
  have hv : Fits fifth (Set.Iic 4)ᶜ (0 : ℕ → ℚ) := by
    intro i hi
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [show 4 + k + 1 = k + 5 by ring]
    trivial
  let u : ℕ → ℚ[X]
    | 0 => X
    | 1 => 5
    | 2 => X ^ 5
    | 3 => 1
    | 4 => X ^ 5 - 1
    | _ => 0
  have hu : Reads fifth 0 (Set.Iic 4) (0 : ℕ → ℚ) u := by
    refine ⟨rfl, fun i hi => ?_, fun i hi hx => ?_⟩
    · simp only [Set.mem_Iic, not_le] at hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
      rw [show 4 + k + 1 = k + 5 by ring]
      simp [u]
    · simp only [Set.mem_Iic] at hi
      interval_cases i
      · exact absurd rfl hx
      · simp [fifth, Entry.Holds, u]
      · exact ⟨5, .inl ⟨by simp [u], rfl⟩⟩
      · simp [fifth, Entry.Holds, u]
      · simp [fifth, Entry.Holds, u]
  have m : missing u 4 = X ^ 5 - X - 1 := by simp only [missing, u]; ring
  have deg : (missing u 4).natDegree = 5 := by rw [m]; compute_degree!
  have lead : IsUnit (missing u 4).leadingCoeff := by
    refine (leadingCoeff_ne_zero.2 fun h => ?_).isUnit
    simp [h] at deg
  obtain ⟨a, -, b, -, c⟩ := loop_kept fifth_loop hv hu lead (by omega)
  refine ⟨AdjoinRoot (missing u 4), inferInstance, inferInstance, _, b, a, ?_, c (by omega)⟩
  have := a 0 trivial
  change AdjoinRoot.mk _ (u 0) = AdjoinRoot.mk _ (u 4) at this
  rw [this]
  change AdjoinRoot.mk _ (u 4) = AdjoinRoot.mk _ (u 4) ^ 5 - 1
  rw [← this]
  exact this.trans (by simp [u])

end Distinctions.Ledger
