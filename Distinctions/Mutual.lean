import Distinctions.Kept
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Unknowns defined through each other

`x = y + 1` and `y = x * x` are two unknowns, each defined through the other. Follow every definition round and each says what its unknown comes back
as, a polynomial in all of them. What is *missing* is that, less the unknown. `Kept.lean` does this for one unknown. Here there may be any number.

* **Several loops can be read at once** (`loops_read`), and what is read is all there is to know (`determined`).
* **They can be kept, together, exactly when the missing parts do not make `1`** (`kept_iff`). `1` is made if it is a sum of the missing parts, each
  times some polynomial. Then nothing fits, in any numbers (`clash`). Otherwise all of them can be kept at once and disturb nothing
  (`mutual_kept`): the old numbers stay apart, and the book fits.
* **Kept, they say no more than the loops** (`mutual_least`).
* **Over the complex numbers that is the same as having values** (`values_iff`). So keeping is never safer, or less safe, than the complex numbers.
* `x = y + 1` with `y = x + 1` makes `2`, and so `1` wherever `2` can be undone (`twoWay_clash`). Where `2` is `0` it fits (`twoWay_mod_two`).

Not covered: a division or an opened pair among the definitions, and how to find whether `1` is made. A Gröbner basis decides it, but that is not
proved here.
-/

set_option linter.unnecessarySeqFocus false

namespace Distinctions.Ledger.Mutual

open MvPolynomial

universe uσ uK

variable {σ : Type uσ} {K : Type uK} {e : Book ℕ} {xs ds : σ → ℕ} {L : Set ℕ} {v : ℕ → K}

/-- The lines `L` hold the unknowns `xs`, each defined as the line `ds`, and whatever their definitions go through. The rest of the book does not
mention them. -/
structure Loops (e : Book ℕ) (xs ds : σ → ℕ) (L : Set ℕ) : Prop where
  apart_xs : Function.Injective xs
  here : ∀ j, xs j ∈ L
  loops : ∀ j, e (xs j) = .defined (ds j)
  apart : ∀ i ∉ L, ∀ k ∈ (e i).mentions, k ∉ L
  plain : ∀ i ∈ L, i ∉ Set.range xs → Plain e i
  before : ∀ i ∈ L, i ∉ Set.range xs → ∀ k ∈ (e i).mentions, k ∉ L ∨ k ∈ Set.range xs ∨ k < i

/-- A reading: every line in the loops as a polynomial in the unknowns, and every other line as the number it was. -/
structure Reads [CommRing K] (e : Book ℕ) (xs : σ → ℕ) (L : Set ℕ) (v : ℕ → K) (u : ℕ → MvPolynomial σ K) : Prop where
  self : ∀ j, u (xs j) = X j
  old : ∀ i ∉ L, u i = C (v i)
  fits : ∀ i ∈ L, i ∉ Set.range xs → (e i).Holds u (u i)

/-- **Several loops can be read at once.** -/
theorem loops_read [CommRing K] (h : Loops e xs ds L) (hv : Fits e Lᶜ v) : ∃ u : ℕ → MvPolynomial σ K, Reads e xs L v u := by
  classical
  let base : ℕ → MvPolynomial σ K := fun j => if hj : j ∈ Set.range xs then X hj.choose else C (v j)
  have bx : ∀ j, base (xs j) = X j := fun j => by
    have hj : xs j ∈ Set.range xs := ⟨j, rfl⟩
    simp only [base, dif_pos hj]
    rw [h.apart_xs hj.choose_spec]
  let step : ∀ i : ℕ, (∀ j, j < i → MvPolynomial σ K) → MvPolynomial σ K := fun i ih =>
    if i ∈ L ∧ i ∉ Set.range xs then work e i fun j => if hj : j < i then ih j hj else base j else base i
  let u : ℕ → MvPolynomial σ K := (wellFounded_lt (α := ℕ)).fix step
  have eq : ∀ i, u i = step i fun j _ => u j := fun i => (wellFounded_lt (α := ℕ)).fix_eq step i
  have ux : ∀ j, u (xs j) = X j := fun j => by
    rw [eq]; simp only [step]; rw [if_neg (fun c => c.2 ⟨j, rfl⟩), bx]
  have uo : ∀ i ∉ L, u i = C (v i) := fun i hi => by
    rw [eq]; simp only [step]; rw [if_neg (fun c => hi c.1)]
    have : i ∉ Set.range xs := by rintro ⟨j, rfl⟩; exact hi (h.here j)
    simp only [base, dif_neg this]
  have uw : ∀ i ∈ L, i ∉ Set.range xs → u i = work e i u := by
    intro i hi hx
    rw [eq]
    simp only [step]
    rw [if_pos ⟨hi, hx⟩]
    refine work_congr fun j hj => ?_
    by_cases lt : j < i
    · simp [lt]
    · rcases h.before i hi hx j hj with o | ⟨k, rfl⟩ | o
      · have : j ∉ Set.range xs := by rintro ⟨k, rfl⟩; exact o (h.here k)
        simp only [lt, dif_neg (not_false), base, dif_neg this, uo j o]
      · simp [lt, bx, ux]
      · exact absurd o lt
  refine ⟨u, ux, uo, fun i hi hx => ?_⟩
  rw [uw i hi hx]
  refine work_holds (h.plain i hi hx) fun n _ k hk => ?_
  by_cases hn : n ∈ L
  · have nx : n ∉ Set.range xs := by rintro ⟨j, rfl⟩; rw [h.loops] at hk; cases hk
    rw [uw n hn nx, work, hk]
  · have : v n = k := by have := hv n hn; rwa [hk] at this
    rw [uo n hn, this, map_intCast]

/-- What is missing for the unknown `j`: what it comes back as, less itself. -/
noncomputable def missing [CommRing K] (u : ℕ → MvPolynomial σ K) (ds : σ → ℕ) (j : σ) : MvPolynomial σ K := u (ds j) - X j

/-- All that the loops make: sums of the missing parts, each times some polynomial. -/
noncomputable def made [CommRing K] (u : ℕ → MvPolynomial σ K) (ds : σ → ℕ) : Ideal (MvPolynomial σ K) := Ideal.span (Set.range (missing u ds))

/-- **What the loops say is all there is.** Wherever they fit, in any numbers that count without end, each line is what was read, worked out at the
values of the unknowns. -/
theorem determined [CommRing K] (h : Loops e xs ds L) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) {A : Type*} [CommRing A] [CharZero A]
    [Algebra K A] {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) (i : ℕ) : w i = aeval (w ∘ xs) (u i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i ∈ L
    swap
    · rw [hu.old i hi, aeval_C, old i hi]
    by_cases hx : i ∈ Set.range xs
    · obtain ⟨j, rfl⟩ := hx
      rw [hu.self, aeval_X]; rfl
    have at' : ∀ j ∈ (e i).mentions, w j = aeval (w ∘ xs) (u j) := by
      intro j hj
      rcases h.before i hi hx j hj with o | ⟨k, rfl⟩ | o
      · rw [hu.old j o, aeval_C, old j o]
      · rw [hu.self, aeval_X]; rfl
      · exact ih j o
    have pl := h.plain i hi hx
    have a := hw i trivial
    have b : (e i).Holds w (aeval (w ∘ xs) (u i)) :=
      (Entry.holds_congr at' _).2 (Entry.holds_hom (aeval (w ∘ xs) : MvPolynomial σ K →ₐ[K] A).toRingHom (hu.fits i hi hx))
    generalize aeval (w ∘ xs) (u i) = z at b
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

/-- So every missing part is `0` there, and so is all that the loops make. -/
theorem made_zero [CommRing K] (h : Loops e xs ds L) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) {A : Type*} [CommRing A] [CharZero A]
    [Algebra K A] {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) :
    ∀ p ∈ made u ds, aeval (w ∘ xs) p = 0 := by
  intro p hp
  have : made u ds ≤ RingHom.ker (aeval (w ∘ xs) : MvPolynomial σ K →ₐ[K] A).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have a := hw (xs j) trivial
    rw [h.loops] at a
    change aeval (w ∘ xs) (u (ds j) - X j) = 0
    rw [map_sub, aeval_X, ← determined h hu hw old (ds j)]
    exact sub_eq_zero.2 a.symm
  exact this hp

/-- Any place where all that the loops make is `0` fits the whole book. -/
theorem fits_at [CommRing K] (h : Loops e xs ds L) (hv : Fits e Lᶜ v) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) {A : Type*} [CommRing A]
    (f : MvPolynomial σ K →+* A) (hf : ∀ j, f (missing u ds j) = 0) : Fits e Set.univ fun i => f (u i) := by
  intro i _
  by_cases hi : i ∈ L
  · by_cases hx : i ∈ Set.range xs
    · obtain ⟨j, rfl⟩ := hx
      rw [h.loops]
      change f (u (xs j)) = f (u (ds j))
      have := hf j
      rw [missing, map_sub, sub_eq_zero] at this
      rw [hu.self, this]
    · exact Entry.holds_hom f (hu.fits i hi hx)
  · have a := Entry.holds_hom (f.comp C) (hv i hi)
    change (e i).Holds (fun i => f (u i)) (f (u i))
    rw [hu.old i hi]
    exact (Entry.holds_congr (fun j hj => by simp [hu.old j (h.apart i hi j hj)]) _).2 a

/-- The numbers with all the unknowns kept. -/
abbrev Kept [CommRing K] (u : ℕ → MvPolynomial σ K) (ds : σ → ℕ) := MvPolynomial σ K ⧸ made u ds

/-- **Kept, they say no more than the loops.** Wherever the book fits, with the old lines as they were, the kept values map onto the values there. -/
theorem mutual_least [CommRing K] (h : Loops e xs ds L) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) {A : Type*} [CommRing A] [CharZero A]
    [Algebra K A] {w : ℕ → A} (hw : Fits e Set.univ w) (old : ∀ i ∉ L, w i = algebraMap K A (v i)) :
    ∃ f : Kept u ds →+* A, ∀ i, f (Ideal.Quotient.mk _ (u i)) = w i :=
  ⟨Ideal.Quotient.lift _ (aeval (w ∘ xs) : MvPolynomial σ K →ₐ[K] A).toRingHom (made_zero h hu hw old), fun i =>
    (determined h hu hw old i).symm⟩

/-- **When the loops make `1`, nothing fits**, in any numbers at all that count without end. -/
theorem clash [CommRing K] (h : Loops e xs ds L) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) (one : (1 : MvPolynomial σ K) ∈ made u ds)
    (A : Type*) [CommRing A] [Nontrivial A] [CharZero A] [Algebra K A] :
    ¬ ∃ w : ℕ → A, Fits e Set.univ w ∧ ∀ i ∉ L, w i = algebraMap K A (v i) := by
  rintro ⟨w, hw, old⟩
  have := made_zero h hu hw old 1 one
  simp at this

/-- **Otherwise they can all be kept, and disturb nothing.** Over a field, in the numbers with every unknown kept, the book fits, every line outside the
loops has the value it had, and the old numbers stay apart. -/
theorem mutual_kept [Field K] (h : Loops e xs ds L) (hv : Fits e Lᶜ v) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u)
    (one : (1 : MvPolynomial σ K) ∉ made u ds) :
    Nontrivial (Kept u ds) ∧ Fits e Set.univ (fun i => Ideal.Quotient.mk (made u ds) (u i)) ∧
      (∀ i ∉ L, Ideal.Quotient.mk (made u ds) (u i) = algebraMap K (Kept u ds) (v i)) ∧ Function.Injective (algebraMap K (Kept u ds)) := by
  have nt : Nontrivial (Kept u ds) := Ideal.Quotient.nontrivial_iff.2 fun top => one (top ▸ Submodule.mem_top)
  refine ⟨nt, fits_at h hv hu _ fun j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩), fun i hi => ?_,
    (algebraMap K (Kept u ds)).injective⟩
  rw [hu.old i hi]; rfl

/-- **They can be kept exactly when the loops do not make `1`.** Over the fractions, or any field that has them, there are only two cases. -/
theorem kept_iff [Field K] [CharZero K] (h : Loops e xs ds L) (hv : Fits e Lᶜ v) {u : ℕ → MvPolynomial σ K} (hu : Reads e xs L v u) :
    (1 : MvPolynomial σ K) ∉ made u ds ↔
      ∃ (A : Type (max uσ uK)) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra K A) (w : ℕ → A), Fits e Set.univ w ∧ ∀ i ∉ L, w i = algebraMap K A (v i) := by
  constructor
  · intro one
    obtain ⟨nt, fits, old, -⟩ := mutual_kept h hv hu one
    exact ⟨_, inferInstance, nt, inferInstance, _, fits, old⟩
  · rintro ⟨A, _, _, _, w, hw, old⟩ one
    have : CharZero A := ⟨fun a b hab => Nat.cast_injective (R := K) ((algebraMap K A).injective (by simpa using hab))⟩
    exact clash h hu one A ⟨w, hw, old⟩

/-- **Over the complex numbers, keeping is having values.** With finitely many unknowns and the old lines in an algebraically closed field, the loops
fit there exactly when they do not make `1`. -/
theorem values_iff [Field K] [CharZero K] [IsAlgClosed K] [Finite σ] (h : Loops e xs ds L) (hv : Fits e Lᶜ v) {u : ℕ → MvPolynomial σ K}
    (hu : Reads e xs L v u) :
    (1 : MvPolynomial σ K) ∉ made u ds ↔ ∃ w : ℕ → K, Fits e Set.univ w ∧ ∀ i ∉ L, w i = v i := by
  constructor
  · intro one
    have z : (zeroLocus K (made u ds)).Nonempty := by
      by_contra c
      rw [Set.not_nonempty_iff_eq_empty] at c
      have := vanishingIdeal_zeroLocus_eq_radical (K := K) (made u ds)
      rw [c, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
      exact one (this ▸ Submodule.mem_top)
    obtain ⟨a, ha⟩ := z
    refine ⟨_, fits_at h hv hu (aeval a : MvPolynomial σ K →ₐ[K] K).toRingHom fun j => ha _ (Ideal.subset_span ⟨j, rfl⟩), fun i hi => ?_⟩
    change aeval a (u i) = v i
    rw [hu.old i hi, aeval_C]; rfl
  · rintro ⟨w, hw, old⟩ one
    exact clash h hu one K ⟨w, hw, old⟩

/-! ## Two unknowns that clash -/

/-- `x = y + 1` and `y = x + 1`, on the lines `0` to `4`. -/
def twoWay : Book ℕ
  | 0 => .defined 3
  | 1 => .defined 4
  | 2 => .whole 1
  | 3 => .closed .split 1 2
  | 4 => .closed .split 0 2
  | _ => .blank

/-- **They make `2`, so nothing fits wherever `2` can be undone.** -/
theorem twoWay_clash (A : Type*) [CommRing A] [Nontrivial A] (two : IsUnit (2 : A)) : ¬ ∃ w : ℕ → A, Fits twoWay Set.univ w := by
  rintro ⟨w, hw⟩
  have h0 : w 0 = w 3 := hw 0 trivial
  have h1 : w 1 = w 4 := hw 1 trivial
  have h2 : w 2 = ((1 : ℤ) : A) := hw 2 trivial
  have h3 : w 3 = w 1 + w 2 := hw 3 trivial
  have h4 : w 4 = w 0 + w 2 := hw 4 trivial
  push_cast at h2
  have : (2 : A) = 0 := by linear_combination -h0 - h1 - h3 - h4 - 2 * h2
  rw [this] at two
  exact not_isUnit_zero two

/-- **Where `2` is `0` they fit**: `x = 0` and `y = 1`. -/
theorem twoWay_mod_two : ∃ w : ℕ → ZMod 2, Fits twoWay Set.univ w := by
  refine ⟨fun i => if i = 1 ∨ i = 2 ∨ i = 4 then 1 else 0, fun i _ => ?_⟩
  rcases i with _ | _ | _ | _ | _ | i <;> simp only [twoWay, Entry.Holds] <;> decide

end Distinctions.Ledger.Mutual
