import Distinctions.Opened
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Slopes: moving one line and following the others

Put `x + s` for a line `x`. Every line that rests on it becomes a series in `s`, and what stands before `s` is its slope. This is what `Slopes` in
`cott-ledger` works out, with no limits and nothing small.

* **What moves simply moves in exactly one way** (`moves`). A line is moved simply if it says outright what it comes to and divides by nothing that
  cannot be undone; or if it is a side of a pair whose sides differ by something that can be undone; or if it goes round a loop that does not follow
  itself step for step (`Simple`). Any numbers will do that hold the whole numbers apart.
* **The method finds it**, one part at a time: `over_next` for a division, `side_next` for a pair, `loop_next` for a loop.
* **Where two sides meet, anything can happen**: no series fits `y * y = x` at `0` (`meet_none`), and two fit `y * y = x * x` (`meet_two`).

`SlopesReal.lean` shows that these are the ordinary slopes.

How much a loop follows itself is read by putting its unknown `ε` further, with `ε * ε = 0`. The proof moves lines in several kinds of numbers at once,
series, cut series and `a + b * ε`, and uses each time that followed lines can go only one way (`lines_unique`).

Not covered: a pair or another loop inside a loop, if it rests on the loop's own unknown; unknowns defined through each other; and a power whose
number moves.
-/

namespace Distinctions.Ledger.Slopes

open PowerSeries TrivSqZeroExt
open scoped DualNumber

variable {K : Type*} {e : Book ℕ} {v : ℕ → K} {N S T : Set ℕ} {x : ℕ}

/-! ## Lines that can be followed -/

/-- A line that says outright what it comes to, once the lines it mentions are known. What it divides by has to be one that can be undone, and a
power has to have a number that stays still (`N`). -/
def Followed [CommRing K] (v : ℕ → K) (N : Set ℕ) : Entry ℕ → Prop
  | .blank => False
  | .completed .polarize _ s => IsUnit (v s)
  | .acted .polarize n _ => n ∈ N
  | .opened _ _ _ => False
  | _ => True

/-- `T` is `S` with lines put on one at a time, each followed from those before it. -/
inductive Lines [CommRing K] (e : Book ℕ) (v : ℕ → K) (N S : Set ℕ) : Set ℕ → Prop
  | none : Lines e v N S S
  | line {T : Set ℕ} {i : ℕ} (h : Lines e v N S T) (new : i ∉ T) (on : (e i).mentions ⊆ T) (f : Followed v N (e i)) :
      Lines e v N S (insert i T)

theorem Lines.sub [CommRing K] (h : Lines e v N S T) : S ⊆ T := by
  induction h with
  | none => exact subset_rfl
  | line _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Lines.closed [CommRing K] (h : Lines e v N S T) {i : ℕ} (hi : i ∈ T) (hS : i ∉ S) : (e i).mentions ⊆ T := by
  induction h with
  | none => exact absurd hi hS
  | line _ _ on _ ih =>
    rcases hi with rfl | hi
    · exact on.trans (Set.subset_insert _ _)
    · exact (ih hi).trans (Set.subset_insert _ _)

/-- `A` is numbers that come down to `K`, and what can be undone there can be undone here. Series do, by what they start with. -/
structure Down (A : Type*) {K : Type*} [CommRing A] [CommRing K] (π : A →+* K) : Prop where
  lift : ∀ a, IsUnit (π a) → IsUnit a

/-- What the lines that stay still come to in `A`: whole numbers stay whole numbers. -/
def Still {A : Type*} [CommRing K] [CommRing A] (v : ℕ → K) (N S : Set ℕ) (w : ℕ → A) : Prop :=
  ∀ n ∈ N, n ∈ S ∧ ∀ m : ℤ, v n = m → w n = m

/-- A followed line comes to one thing at most. -/
theorem holds_unique [CommRing K] [CharZero K] {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) {E : Entry ℕ} (f : Followed v N E)
    {w : ℕ → A} (hw : ∀ i ∈ E.mentions, π (w i) = v i) {a b : A} (ha : E.Holds w a) (hb : E.Holds w b) : a = b := by
  have : CharZero A := ⟨fun m n h => Nat.cast_injective (R := K) (by simpa using congrArg π h)⟩
  rcases E with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> simp only [Entry.Holds] at ha hb
  · exact f.elim
  · exact ha.trans hb.symm
  · exact ha.trans hb.symm
  · exact ha.trans hb.symm
  · exact add_right_cancel (ha.trans hb.symm)
  · have u : IsUnit (w s) := hπ.lift _ (by rw [hw s (by simp [Entry.mentions])]; exact f)
    exact u.mul_right_cancel (ha.trans hb.symm)
  · exact ha.trans hb.symm
  · obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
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
      calc a = a * (b * w y ^ k) := by rw [m2, mul_one]
        _ = b * (a * w y ^ k) := by ring
        _ = b := by rw [k2, mul_one]
  · exact f.elim
  · exact ha.trans hb.symm

/-- And to one thing at least, which comes down to what it was. -/
theorem holds_exists [CommRing K] {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) {E : Entry ℕ} (f : Followed v N E)
    {w : ℕ → A} (hw : ∀ i ∈ E.mentions, π (w i) = v i) (st : Still v N S w) {c : K} (hc : E.Holds v c) :
    ∃ a, π a = c ∧ E.Holds w a := by
  rcases E with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, o⟩ | d <;> simp only [Entry.Holds] at hc ⊢
  · exact f.elim
  · exact ⟨n, by simp [hc], rfl⟩
  · exact ⟨_, by rw [map_add, hw l (by simp [Entry.mentions]), hw r (by simp [Entry.mentions]), hc], rfl⟩
  · exact ⟨_, by rw [map_mul, hw l (by simp [Entry.mentions]), hw r (by simp [Entry.mentions]), hc], rfl⟩
  · exact ⟨w t - w s, by rw [map_sub, hw t (by simp [Entry.mentions]), hw s (by simp [Entry.mentions]), ← hc, add_sub_cancel_right],
      sub_add_cancel _ _⟩
  · have hs := hw s (by simp [Entry.mentions])
    obtain ⟨u, hu⟩ := hπ.lift (w s) (by rw [hs]; exact f)
    have uv : v s * π ↑u⁻¹ = 1 := by rw [← hs, ← hu, ← map_mul, Units.mul_inv, map_one]
    refine ⟨w t * ↑u⁻¹, ?_, by rw [← hu, mul_assoc, Units.inv_mul, mul_one]⟩
    rw [map_mul, hw t (by simp [Entry.mentions]), ← hc, mul_assoc, uv, mul_one]
  · exact ⟨_, by rw [map_mul, hw n (by simp [Entry.mentions]), hw y (by simp [Entry.mentions]), hc], rfl⟩
  · have hy := hw y (by simp [Entry.mentions])
    obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hc
    · exact ⟨w y ^ k, by rw [map_pow, hy, h2], k, .inl ⟨by simpa using (st n f).2 k (by simpa using h1), rfl⟩⟩
    · obtain ⟨u, hu⟩ := hπ.lift (w y ^ k) (by rw [map_pow, hy]; exact .of_mul_eq_one_right _ h2)
      refine ⟨↑u⁻¹, ?_, k, .inr ⟨by simpa using (st n f).2 (-k) (by simpa using h1), by rw [← hu, Units.inv_mul]⟩⟩
      have : π ↑u⁻¹ * v y ^ k = 1 := by rw [← hy, ← map_pow, ← hu, ← map_mul, Units.inv_mul, map_one]
      calc π ↑u⁻¹ = π ↑u⁻¹ * (c * v y ^ k) := by rw [h2, mul_one]
        _ = c * (π ↑u⁻¹ * v y ^ k) := by ring
        _ = c := by rw [this, mul_one]
  · exact f.elim
  · exact ⟨_, by rw [hw d (by simp [Entry.mentions]), hc], rfl⟩

/-- **Followed lines go where what they rest on goes, in one way.** `w₀` says where the lines in `S` go. -/
theorem lines_exist [CommRing K] {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) (h : Lines e v N S T)
    (hv : ∀ i ∈ T, i ∉ S → (e i).Holds v (v i)) {w₀ : ℕ → A} (h₀ : ∀ i ∈ S, π (w₀ i) = v i) (st : Still v N S w₀) :
    ∃ w : ℕ → A, (∀ i ∈ S, w i = w₀ i) ∧ (∀ i ∈ T, π (w i) = v i) ∧ ∀ i ∈ T, i ∉ S → (e i).Holds w (w i) := by
  induction h with
  | none => exact ⟨w₀, fun _ _ => rfl, h₀, fun i hi hS => absurd hi hS⟩
  | @line T i h new on f ih =>
    obtain ⟨w, w1, w2, w3⟩ := ih fun j hj => hv j (.inr hj)
    have iS : i ∉ S := fun c => new (h.sub c)
    have st' : Still v N S w := fun n hn => ⟨(st n hn).1, fun m hm => (w1 n (st n hn).1).trans ((st n hn).2 m hm)⟩
    obtain ⟨a, a1, a2⟩ := holds_exists hπ f (fun j hj => w2 j (on hj)) st' (hv i (.inl rfl) iS)
    have ne : ∀ j ∈ T, Function.update w i a j = w j := fun j hj => Function.update_of_ne (fun c : j = i => new (c ▸ hj)) _ _
    refine ⟨Function.update w i a, fun j hj => (ne j (h.sub hj)).trans (w1 j hj), ?_, ?_⟩
    · rintro j (rfl | hj)
      · rwa [Function.update_self]
      · rw [ne j hj, w2 j hj]
    · rintro j (rfl | hj) hS
      · rw [Function.update_self]
        exact (Entry.holds_congr (fun k hk => ne k (on hk)) _).2 a2
      · rw [ne j hj]
        exact (Entry.holds_congr (fun k hk => ne k (h.closed hj hS hk)) _).2 (w3 j hj hS)

theorem lines_unique [CommRing K] [CharZero K] {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) (h : Lines e v N S T)
    {w w' : ℕ → A} (same : ∀ i ∈ S, w i = w' i) (hw : ∀ i ∈ T, π (w i) = v i)
    (f : ∀ i ∈ T, i ∉ S → (e i).Holds w (w i)) (f' : ∀ i ∈ T, i ∉ S → (e i).Holds w' (w' i)) : ∀ i ∈ T, w i = w' i := by
  induction h with
  | none => exact same
  | @line T i h new on fo ih =>
    have old := ih (fun j hj => hw j (.inr hj)) (fun j hj => f j (.inr hj)) fun j hj => f' j (.inr hj)
    rintro j (rfl | hj)
    · have iS : j ∉ S := fun c => new (h.sub c)
      exact holds_unique hπ fo (fun k hk => hw k (.inr (on hk))) (f j (.inl rfl) iS)
        ((Entry.holds_congr (fun k hk => old k (on hk)) _).2 (f' j (.inl rfl) iS))
    · exact old j hj

/-! ## A nudge -/

/-- `a + b * ε` sent to `a + b * h`, where `h * h = 0`. -/
def nudged {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (h : B) (hh : h * h = 0) : A[ε] →+* B where
  toFun a := f a.fst + f a.snd * h
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [fst_add, snd_add, map_add]; ring
  map_mul' a b := by
    simp only [fst_mul, DualNumber.snd_mul, map_add, map_mul]
    linear_combination -(f a.snd * f b.snd) * hh

theorem down_dual [CommRing K] {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) :
    Down A[ε] (π.comp (fstHom A A A).toRingHom) :=
  ⟨fun _ ha => isUnit_iff_isUnit_fst.2 (hπ.lift _ ha)⟩

/-- How the lines from `S` and `y` to `T` follow `y`: `y` is put `ε` further, where `ε * ε = 0`, and the lines in `S` are kept where they are. What
stands before `ε` on a line is how much it follows. -/
structure Follows [CommRing K] (e : Book ℕ) (v : ℕ → K) (S : Set ℕ) (y : ℕ) (T : Set ℕ) (z : ℕ → K[ε]) : Prop where
  old : ∀ i ∈ S, z i = inl (v i)
  self : z y = inl (v y) + ε
  starts : ∀ i ∈ T, (z i).fst = v i
  fits : ∀ i ∈ T, i ∉ insert y S → (e i).Holds z (z i)

/-- **If one line moves by a nudge, the rest of the loop moves by that nudge times how much it follows.** -/
theorem follow_nudge [CommRing K] [CharZero K] {y : ℕ} (hy : y ∉ S) (hN : N ⊆ S) (h : Lines e v N (insert y S) T)
    {z : ℕ → K[ε]} (hz : Follows e v S y T z) (hv : ∀ i ∈ T, i ∉ insert y S → (e i).Holds v (v i))
    {A : Type*} [CommRing A] {π : A →+* K} (hπ : Down A π) {w : ℕ → A} (hw : ∀ i ∈ T, π (w i) = v i)
    (fw : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w (w i)) (st : Still v N (insert y S) w) :
    ∃ δ : ℕ → A, (∀ i ∈ T, π (δ i) = (z i).snd) ∧
      ∀ {B : Type _} [CommRing B] {ρ : B →+* K}, Down B ρ → ∀ (f : A →+* B), ρ.comp f = π → ∀ (t : B), t * t = 0 → ρ t = 0 →
        ∀ w' : ℕ → B, (∀ i ∈ S, w' i = f (w i)) → w' y = f (w y) + t → (∀ i ∈ T, i ∉ insert y S → (e i).Holds w' (w' i)) →
          ∀ i ∈ T, w' i = f (w i) + f (δ i) * t := by
  classical
  let w₀ : ℕ → A[ε] := fun i => if i = y then inl (w y) + ε else inl (w i)
  have w₀y : w₀ y = inl (w y) + ε := if_pos rfl
  have w₀S : ∀ i ∈ S, w₀ i = inl (w i) := fun i hi => if_neg fun c : i = y => hy (c ▸ hi)
  have sub := h.sub
  obtain ⟨W, W1, W2, W3⟩ := lines_exist (down_dual hπ) h hv (w₀ := w₀) (fun i hi => by
      change π (w₀ i).fst = v i
      rcases hi with rfl | hi
      · rw [w₀y]; simpa using hw i (sub (.inl rfl))
      · rw [w₀S i hi]; simpa using hw i (sub (.inr hi)))
    (fun n hn => ⟨.inr (hN hn), fun m hm => by rw [w₀S n (hN hn), (st n hn).2 m hm]; exact inl_intCast _⟩)
  have wy := W1 y (.inl rfl)
  have wS : ∀ i ∈ S, W i = inl (w i) := fun i hi => (W1 i (.inr hi)).trans (w₀S i hi)
  rw [w₀y] at wy
  -- without the nudge it is `w`
  have wf : ∀ i ∈ T, (W i).fst = w i := lines_unique (w := fun i => (W i).fst) hπ h
    (by
      rintro i (rfl | hi)
      · simp [wy]
      · simp [wS i hi])
    W2 (fun i hi hS => Entry.holds_hom (fstHom A A A).toRingHom (W3 i hi hS)) fw
  -- and brought down it is `z`
  let down : A[ε] →+* K[ε] := nudged ((inlHom K K).comp π) ε DualNumber.eps_mul_eps
  have wz : ∀ i ∈ T, down (W i) = z i := by
    refine lines_unique (w := fun i => down (W i)) (down_dual (π := RingHom.id K) ⟨fun _ h => h⟩) h ?_ (fun i hi => ?_)
      (fun i hi hS => Entry.holds_hom down (W3 i hi hS)) hz.fits
    · rintro i (rfl | hi)
      · simp [wy, down, nudged, hz.self, hw i (sub (.inl rfl))]
      · simp [wS i hi, down, nudged, hz.old i hi, hw i (sub (.inr hi))]
    · simpa [down, nudged] using W2 i hi
  refine ⟨fun i => (W i).snd, fun i hi => by simpa [down, nudged] using congrArg snd (wz i hi), ?_⟩
  intro B _ ρ hρ f hf t tt ρt w' old wy' fw' i hi
  have hf' : ∀ a, ρ (f a) = π a := fun a => congrArg (· a) hf
  have := lines_unique (w := fun i => nudged f t tt (W i)) hρ h (w' := w') ?_ (fun j hj => ?_)
    (fun j hj hS => Entry.holds_hom (nudged f t tt) (W3 j hj hS)) fw' i hi
  · rw [← this, ← wf i hi]; rfl
  · rintro j (rfl | hj)
    · simp [wy, nudged, wy']
    · simp [wS j hj, nudged, old j hj]
  · simp only [nudged, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul, hf', ρt, mul_zero, add_zero]
    exact W2 j hj

/-! ## Closing in on a series -/

/-- **A rule that gets one more part right each time has one series that it leaves alone.** -/
theorem closes_in [CommRing K] (c : K) (F : K⟦X⟧ → K⟦X⟧) (start : ∀ g, constantCoeff g = c → constantCoeff (F g) = c)
    (more : ∀ k, 1 ≤ k → ∀ g g', constantCoeff g = c → constantCoeff g' = c → X ^ k ∣ g' - g → X ^ (k + 1) ∣ F g' - F g) :
    ∃! g, constantCoeff g = c ∧ F g = g := by
  have all : ∀ g : K⟦X⟧, (∀ k, 1 ≤ k → X ^ k ∣ g) → g = 0 := fun g h => by
    ext n
    simpa using X_pow_dvd_iff.1 (h (n + 1) (by omega)) n (by omega)
  have one : ∀ g g' : K⟦X⟧, constantCoeff g = c → constantCoeff g' = c → X ^ 1 ∣ g' - g := fun g g' h h' => by
    rw [pow_one, X_dvd_iff, map_sub, h, h', sub_self]
  let G : ℕ → K⟦X⟧ := fun n => F^[n] (C c)
  have G0 : ∀ n, constantCoeff (G n) = c := fun n => by
    induction n with
    | zero => simp [G]
    | succ n ih => simp only [G, Function.iterate_succ_apply']; exact start _ ih
  have Gs : ∀ n, G (n + 1) = F (G n) := fun n => Function.iterate_succ_apply' _ _ _
  have near : ∀ n, X ^ (n + 1) ∣ G (n + 1) - G n := fun n => by
    induction n with
    | zero => exact one _ _ (G0 _) (G0 _)
    | succ n ih => rw [Gs (n + 1), Gs n]; rw [Gs n] at ih; exact more _ (by omega) _ _ (G0 _) (by rw [← Gs]; exact G0 _) ih
  have far : ∀ n m, X ^ (n + 1) ∣ G (n + m) - G n := fun n m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := dvd_add ((pow_dvd_pow X (by omega : n + 1 ≤ n + m + 1)).trans (near (n + m))) ih
      rwa [sub_add_sub_cancel] at this
  let g : K⟦X⟧ := PowerSeries.mk fun n => coeff n (G n)
  have gG : ∀ n, X ^ (n + 1) ∣ g - G n := fun n => X_pow_dvd_iff.2 fun m hm => by
    have := X_pow_dvd_iff.1 (far m (n - m)) m (by omega)
    rw [Nat.add_sub_cancel' (by omega), map_sub, sub_eq_zero] at this
    simp [g, this]
  have g0 : constantCoeff g = c := by
    have := X_dvd_iff.1 (by simpa using gG 0)
    rw [map_sub, G0, sub_eq_zero] at this
    exact this
  refine ⟨g, ⟨g0, ?_⟩, ?_⟩
  · rw [← sub_eq_zero]
    refine all _ fun k hk => ?_
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have a := more _ (by omega) _ _ (G0 n) g0 (gG n)
    rw [← Gs] at a
    have := dvd_sub a (gG (n + 1))
    rw [sub_sub_sub_cancel_right] at this
    exact (pow_dvd_pow X (by omega)).trans this
  · rintro g' ⟨h0, h⟩
    rw [← sub_eq_zero]
    refine all _ fun k hk => ?_
    induction k, hk using Nat.le_induction with
    | base => exact one _ _ g0 h0
    | succ k hk ih =>
      have fg : F g = g := by
        rw [← sub_eq_zero]
        refine all _ fun k hk => ?_
        obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
        have a := more _ (by omega) _ _ (G0 n) g0 (gG n)
        rw [← Gs] at a
        have := dvd_sub a (gG (n + 1))
        rw [sub_sub_sub_cancel_right] at this
        exact (pow_dvd_pow X (by omega)).trans this
      have := more k hk _ _ g0 h0 ih
      rwa [h, fg] at this

theorem down_series [CommRing K] : Down K⟦X⟧ (constantCoeff (R := K)) := ⟨fun _ h => isUnit_iff_constantCoeff.2 h⟩

/-- Series cut off after `k + 1` parts. -/
abbrev Cut (K : Type*) [CommRing K] (k : ℕ) := K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ (k + 1)}

/-- What a cut series starts with. -/
noncomputable def cutStart [CommRing K] (k : ℕ) : Cut K k →+* K :=
  Ideal.Quotient.lift _ constantCoeff fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp

theorem down_cut [CommRing K] (k : ℕ) : Down (Cut K k) (cutStart k) := ⟨fun a ha => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (isUnit_iff_constantCoeff.2 ha).map _⟩

/-- **What a loop comes back as, when its unknown moves by `c` at the `k`-th part.** Nothing before that part changes, and at that part
the change is `c` times how much the definition follows. This is one step of `itself` in `Slopes.java`. -/
theorem loop_step [CommRing K] [CharZero K] {y : ℕ} (hy : y ∉ S) (hN : N ⊆ S) (h : Lines e v N (insert y S) T)
    {z : ℕ → K[ε]} (hz : Follows e v S y T z) (hv : ∀ i ∈ T, i ∉ insert y S → (e i).Holds v (v i))
    {w w' : ℕ → K⟦X⟧} (hw : ∀ i ∈ T, constantCoeff (w i) = v i)
    (fw : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w (w i)) (fw' : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w' (w' i))
    (st : ∀ n ∈ N, w n = C (v n)) (same : ∀ i ∈ S, w' i = w i) {k : ℕ} (hk : 1 ≤ k) {c : K⟦X⟧} (hc : w' y = w y + X ^ k * c) :
    ∀ i ∈ T, X ^ (k + 1) ∣ w' i - (w i + X ^ k * (C (z i).snd * c)) := by
  intro i hi
  obtain ⟨δ, d1, d2⟩ := follow_nudge hy hN h hz hv down_series hw fw fun n hn => ⟨.inr (hN hn), fun m hm => by rw [st n hn, hm, map_intCast]⟩
  let q := Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ (k + 1)})
  have zero : ∀ a, q a = 0 ↔ X ^ (k + 1) ∣ a := fun a => by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have := d2 (down_cut k) q (by ext a; rfl) (q (X ^ k * c))
    (by rw [← map_mul, zero]; exact ⟨X ^ (k - 1) * c ^ 2, by
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring⟩)
    (by change constantCoeff (X ^ k * c) = 0; simp [show k ≠ 0 by omega])
    (fun j => q (w' j)) (fun j hj => by rw [same j hj]) (by rw [hc, map_add]) (fun j hj hS => Entry.holds_hom q (fw' j hj hS)) i hi
  rw [← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, zero] at this
  obtain ⟨b, hb⟩ : X ∣ δ i - C (z i).snd := by rw [X_dvd_iff, map_sub, d1 i hi, constantCoeff_C, sub_self]
  have e2 : w' i - (w i + X ^ k * (C (z i).snd * c)) = w' i - (w i + δ i * (X ^ k * c)) + X ^ (k + 1) * (b * c) := by
    linear_combination (X ^ k * c) * hb
  rw [e2]
  exact dvd_add this (dvd_mul_right _ _)

/-! ## What moves simply -/

/-- `T` can be moved simply by moving `x`, if it is put together so: lines that stay still, and `x`; then a line followed from those there; or a pair
whose two sides differ by something that can be undone; or a loop that does not follow itself step for step. -/
inductive Simple [CommRing K] (e : Book ℕ) (v : ℕ → K) (x : ℕ) (N : Set ℕ) : Set ℕ → Prop
  | start : Simple e v x N (insert x N)
  | line {T : Set ℕ} {i : ℕ} (h : Simple e v x N T) (new : i ∉ T) (on : (e i).mentions ⊆ T) (f : Followed v N (e i)) :
      Simple e v x N (insert i T)
  | pair {T : Set ℕ} {a b s p : ℕ} (h : Simple e v x N T) (ha : a ∉ T) (hb : b ∉ T) (ab : a ≠ b) (hs : s ∈ T) (hp : p ∈ T)
      (ea : e a = .opened s p b) (eb : e b = .opened s p a) (differ : IsUnit (v a - v b)) : Simple e v x N (insert a (insert b T))
  | loop {S T : Set ℕ} {y d : ℕ} {z : ℕ → K[ε]} (h : Simple e v x N S) (hy : y ∉ S) (ey : e y = .defined d)
      (round : Lines e v N (insert y S) T) (hd : d ∈ T) (hz : Follows e v S y T z) (apart : IsUnit (1 - (z d).snd)) : Simple e v x N T

theorem Simple.sub [CommRing K] (h : Simple e v x N T) : insert x N ⊆ T := by
  induction h with
  | start => exact subset_rfl
  | line _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | pair _ _ _ _ _ _ _ _ _ ih => exact ih.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  | loop _ _ _ round _ _ _ ih => exact ih.trans ((Set.subset_insert _ _).trans round.sub)

theorem Simple.closed [CommRing K] (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) {i : ℕ} (hi : i ∈ T) (hx : i ≠ x) :
    (e i).mentions ⊆ T := by
  induction h with
  | start => exact (still i (hi.resolve_left hx)).trans (Set.subset_insert _ _)
  | line _ _ on _ ih =>
    rcases hi with rfl | hi
    · exact on.trans (Set.subset_insert _ _)
    · exact (ih hi).trans (Set.subset_insert _ _)
  | @pair T a b s p _ _ _ _ hs hp ea eb _ ih =>
    rcases hi with rfl | rfl | hi
    · rw [ea]; rintro j (rfl | rfl | rfl) <;> simp [hs, hp]
    · rw [eb]; rintro j (rfl | rfl | rfl) <;> simp [hs, hp]
    · exact (ih hi).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  | @loop S T y d z _ _ ey round hd _ _ ih =>
    by_cases hS : i ∈ insert y S
    · rcases hS with rfl | hS
      · rw [ey]; rintro j rfl; exact hd
      · exact (ih hS).trans ((Set.subset_insert _ _).trans round.sub)
    · exact round.closed hi hS

theorem Lines.powers [CommRing K] (h : Lines e v N S T) {i n y : ℕ} (hi : i ∈ T) (hS : i ∉ S) (hE : e i = .acted .polarize n y) : n ∈ N := by
  induction h with
  | none => exact absurd hi hS
  | line _ _ _ f ih =>
    rcases hi with rfl | hi
    · rw [hE] at f; exact f
    · exact ih hi

/-- The number of a power never moves. -/
theorem Simple.powers [CommRing K] (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) {i n y : ℕ} (hi : i ∈ T) (hx : i ≠ x)
    (hE : e i = .acted .polarize n y) : n ∈ N := by
  induction h with
  | start => exact still i (hi.resolve_left hx) (by simp [hE, Entry.mentions])
  | line _ _ _ f ih =>
    rcases hi with rfl | hi
    · rw [hE] at f; exact f
    · exact ih hi
  | pair _ _ _ _ _ _ ea eb _ ih =>
    rcases hi with rfl | rfl | hi
    · rw [ea] at hE; cases hE
    · rw [eb] at hE; cases hE
    · exact ih hi
  | @loop S T y' d z _ _ ey round _ _ _ ih =>
    by_cases hS : i ∈ insert y' S
    · rcases hS with rfl | hS
      · rw [ey] at hE; cases hE
      · exact ih hS
    · exact round.powers hi hS hE

/-- Where the lines in `T` go when `x` goes along `g`: the lines in `N` stay, each line starts where it was, and all of them go on fitting. -/
structure Moved [CommRing K] (e : Book ℕ) (v : ℕ → K) (x : ℕ) (N T : Set ℕ) (g : K⟦X⟧) (w : ℕ → K⟦X⟧) : Prop where
  still : ∀ i ∈ N, w i = C (v i)
  self : w x = g
  starts : ∀ i ∈ T, constantCoeff (w i) = v i
  fits : ∀ i ∈ T, i ≠ x → (e i).Holds w (w i)

/-- **What moves simply moves in exactly one way.** Put any series that starts at `v x` for `x`, such as `v x + X`. Then every line in `T` is one series
that starts where the line was, with everything still fitting, and there is no other. -/
theorem moves [CommRing K] [CharZero K] (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) (hx : x ∉ N)
    (hv : ∀ i ∈ T, i ≠ x → (e i).Holds v (v i)) {g : K⟦X⟧} (hg : constantCoeff g = v x) :
    ∃ w, Moved e v x N T g w ∧ ∀ w', Moved e v x N T g w' → ∀ i ∈ T, w' i = w i := by
  induction h with
  | start =>
    classical
    let w : ℕ → K⟦X⟧ := fun i => if i = x then g else C (v i)
    have wx : w x = g := if_pos rfl
    have wN : ∀ i ∈ N, w i = C (v i) := fun i hi => if_neg fun c : i = x => hx (c ▸ hi)
    refine ⟨w, ⟨wN, wx, ?_, fun i hi ne => ?_⟩, fun w' m i hi => ?_⟩
    · rintro i (rfl | hi)
      · rw [wx, hg]
      · rw [wN i hi, constantCoeff_C]
    · have iN := hi.resolve_left ne
      rw [wN i iN]
      exact (Entry.holds_congr (fun j hj => wN j (still i iN hj)) _).2 (Entry.holds_hom (C (R := K)) (hv i hi ne))
    · rcases hi with rfl | hi
      · rw [m.self, wx]
      · rw [m.still i hi, wN i hi]
  | @line T i h new on f ih =>
    obtain ⟨w, m, u⟩ := ih fun j hj => hv j (.inr hj)
    have xT : x ∈ T := h.sub (.inl rfl)
    have NT : N ⊆ T := fun n hn => h.sub (.inr hn)
    have L : Lines e v N T (insert i T) := .line .none new on f
    obtain ⟨W, W1, W2, W3⟩ := lines_exist down_series L (fun j hj hS => hv j hj fun c => hS (c ▸ xT)) m.starts
      fun n hn => ⟨NT hn, fun k hk => by rw [m.still n hn, hk, map_intCast]⟩
    refine ⟨W, ⟨fun n hn => (W1 n (NT hn)).trans (m.still n hn), (W1 x xT).trans m.self, W2, fun j hj ne => ?_⟩, fun w' m' => ?_⟩
    · by_cases jT : j ∈ T
      · rw [W1 j jT]
        exact (Entry.holds_congr (fun k hk => W1 k (h.closed still jT ne hk)) _).2 (m.fits j jT ne)
      · exact W3 j hj jT
    · have old := u w' ⟨m'.still, m'.self, fun j hj => m'.starts j (.inr hj), fun j hj => m'.fits j (.inr hj)⟩
      exact lines_unique down_series L (fun j hj => (old j hj).trans (W1 j hj).symm) m'.starts
        (fun j hj hS => m'.fits j hj fun c => hS (c ▸ xT)) W3
  | @pair T a b s p h ha hb ab hs hp ea eb differ ih =>
    obtain ⟨w, m, u⟩ := ih fun j hj => hv j (.inr (.inr hj))
    have xT : x ∈ T := h.sub (.inl rfl)
    have ax : a ≠ x := fun c => ha (c ▸ xT)
    have bx : b ≠ x := fun c => hb (c ▸ xT)
    have va := hv a (.inl rfl) ax
    rw [ea] at va
    obtain ⟨va1, va2⟩ := va
    obtain ⟨t, ht⟩ := differ
    have tt : (↑t⁻¹ : K) * (v a - v b) = 1 := by rw [← ht, Units.inv_mul]
    let F : K⟦X⟧ → K⟦X⟧ := fun q => q - C (↑t⁻¹ : K) * (q * q - w s * q + w p)
    have fix : ∀ q, F q = q ↔ q * q - w s * q + w p = 0 := fun q => by
      simp only [F, sub_eq_self]
      refine ⟨fun z => ?_, fun z => by rw [z, mul_zero]⟩
      calc _ = C (t : K) * (C (↑t⁻¹ : K) * (q * q - w s * q + w p)) := by rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
        _ = 0 := by rw [z, mul_zero]
    obtain ⟨q, ⟨q0, hq⟩, qu⟩ := closes_in (v a) F
      (fun q hq => by simp only [F, map_sub, map_mul, map_add, hq, constantCoeff_C, m.starts s hs, m.starts p hp]
                      linear_combination -(↑t⁻¹ : K) * (v a * va1 - va2))
      (fun k hk q q' h0 h0' ⟨c, hc⟩ => by
        have e1 : F q' - F q = X ^ k * (c * (1 - C (↑t⁻¹ : K) * (q' + q - w s))) := by
          simp only [F]; linear_combination (1 - C (↑t⁻¹ : K) * (q' + q - w s)) * hc
        obtain ⟨r, hr⟩ : X ∣ 1 - C (↑t⁻¹ : K) * (q' + q - w s) := by
          rw [X_dvd_iff]
          simp only [map_sub, map_mul, map_add, map_one, h0, h0', constantCoeff_C, m.starts s hs]
          linear_combination -tt - (↑t⁻¹ : K) * va1
        rw [e1, hr]
        exact ⟨c * r, by ring⟩)
    rw [fix] at hq
    let W : ℕ → K⟦X⟧ := fun i => if i = a then q else if i = b then w s - q else w i
    have Wa : W a = q := if_pos rfl
    have Wb : W b = w s - q := by simp [W, ab.symm]
    have WT : ∀ i ∈ T, W i = w i := fun i hi => by
      simp [W, show i ≠ a from fun c => ha (c ▸ hi), show i ≠ b from fun c => hb (c ▸ hi)]
    have NT : N ⊆ T := fun n hn => h.sub (.inr hn)
    refine ⟨W, ⟨fun n hn => (WT n (NT hn)).trans (m.still n hn), (WT x xT).trans m.self, ?_, ?_⟩, fun w' m' => ?_⟩
    · rintro i (rfl | rfl | hi)
      · rw [Wa, q0]
      · rw [Wb, map_sub, m.starts s hs, q0]; linear_combination -va1
      · rw [WT i hi, m.starts i hi]
    · rintro i (rfl | rfl | hi) ne
      · rw [ea]; simp only [Entry.Holds]; rw [Wa, Wb, WT s hs, WT p hp]
        exact ⟨by ring, by linear_combination -hq⟩
      · rw [eb]; simp only [Entry.Holds]; rw [Wa, Wb, WT s hs, WT p hp]
        exact ⟨by ring, by linear_combination -hq⟩
      · rw [WT i hi]
        exact (Entry.holds_congr (fun k hk => WT k (h.closed still hi ne hk)) _).2 (m.fits i hi ne)
    · have old := u w' ⟨m'.still, m'.self, fun j hj => m'.starts j (.inr (.inr hj)), fun j hj => m'.fits j (.inr (.inr hj))⟩
      have fa := m'.fits a (.inl rfl) ax
      rw [ea] at fa
      obtain ⟨f1, f2⟩ := fa
      rw [old s hs] at f1
      rw [old p hp] at f2
      have qa : w' a = q := qu _ ⟨m'.starts a (.inl rfl), (fix _).2 (by linear_combination w' a * f1 - f2)⟩
      rintro i (rfl | rfl | hi)
      · rw [Wa, qa]
      · rw [Wb, ← qa]; linear_combination f1
      · rw [WT i hi, old i hi]
  | @loop S T y d z h hy ey round hd hz ap ih =>
    have ST : S ⊆ T := (Set.subset_insert _ _).trans round.sub
    have yT : y ∈ T := round.sub (.inl rfl)
    have xS : x ∈ S := h.sub (.inl rfl)
    have yx : y ≠ x := fun c => hy (c ▸ xS)
    have NS : N ⊆ S := fun n hn => h.sub (.inr hn)
    obtain ⟨w, m, u⟩ := ih fun j hj => hv j (ST hj)
    have hv' : ∀ i ∈ T, i ∉ insert y S → (e i).Holds v (v i) := fun i hi hS => hv i hi fun c => hS (.inr (c ▸ xS))
    have vyd : v y = v d := by have := hv y yT yx; rwa [ey] at this
    -- for each series put for `y`, the lines of the loop go with it
    have go : ∀ q : K⟦X⟧, ∃ W : ℕ → K⟦X⟧, constantCoeff q = v y → W y = q ∧ (∀ i ∈ S, W i = w i) ∧ (∀ i ∈ T, constantCoeff (W i) = v i) ∧
        ∀ i ∈ T, i ∉ insert y S → (e i).Holds W (W i) := fun q => by
      by_cases hq : constantCoeff q = v y
      swap
      · exact ⟨w, fun c => absurd c hq⟩
      have uS : ∀ i ∈ S, Function.update w y q i = w i := fun i hi => Function.update_of_ne (fun c : i = y => hy (c ▸ hi)) _ _
      obtain ⟨W, W1, W2, W3⟩ := lines_exist down_series round hv' (w₀ := Function.update w y q)
        (by rintro i (rfl | hi)
            · rwa [Function.update_self]
            · rw [uS i hi, m.starts i hi])
        fun n hn => ⟨.inr (NS hn), fun k hk => by rw [uS n (NS hn), m.still n hn, hk, map_intCast]⟩
      exact ⟨W, fun _ => ⟨by rw [W1 y (.inl rfl), Function.update_self], fun i hi => by rw [W1 i (.inr hi), uS i hi], W2, W3⟩⟩
    choose W hW using go
    obtain ⟨t, ht⟩ := ap
    have tt : (↑t⁻¹ : K) * (1 - (z d).snd) = 1 := by rw [← ht, Units.inv_mul]
    let F : K⟦X⟧ → K⟦X⟧ := fun q => q + C (↑t⁻¹ : K) * (W q d - q)
    have fix : ∀ q, F q = q ↔ W q d = q := fun q => by
      simp only [F, add_eq_left]
      refine ⟨fun z => ?_, fun z => by rw [z, sub_self, mul_zero]⟩
      rw [← sub_eq_zero]
      calc _ = C (t : K) * (C (↑t⁻¹ : K) * (W q d - q)) := by rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
        _ = 0 := by rw [z, mul_zero]
    obtain ⟨q, ⟨q0, hq⟩, qu⟩ := closes_in (v y) F
      (fun q hq => by simp [F, hq, (hW q hq).2.2.1 d hd, vyd])
      (fun k hk q q' h0 h0' ⟨c, hc⟩ => by
        obtain ⟨a1, a2, a3, a4⟩ := hW q h0
        obtain ⟨b1, b2, b3, b4⟩ := hW q' h0'
        obtain ⟨r, hr⟩ := loop_step hy NS round hz hv' a3 a4 b4 (fun n hn => (a2 n (NS hn)).trans (m.still n hn))
          (fun i hi => (b2 i hi).trans (a2 i hi).symm) hk (c := c) (by rw [a1, b1]; linear_combination hc) d hd
        have tt' : (C (↑t⁻¹ : K) : K⟦X⟧) * (1 - C (z d).snd) = 1 := by rw [← map_one (C (R := K)), ← map_sub, ← map_mul, tt]
        exact ⟨C (↑t⁻¹ : K) * r, by simp only [F]; linear_combination C (↑t⁻¹ : K) * hr + (1 - C (↑t⁻¹ : K)) * hc - X ^ k * c * tt'⟩)
    rw [fix] at hq
    obtain ⟨a1, a2, a3, a4⟩ := hW q q0
    refine ⟨W q, ⟨fun n hn => (a2 n (NS hn)).trans (m.still n hn), (a2 x xS).trans m.self, a3, fun i hi ne => ?_⟩, fun w' m' => ?_⟩
    · by_cases iS : i ∈ insert y S
      · rcases iS with rfl | iS
        · rw [ey]; exact a1.trans hq.symm
        · rw [a2 i iS]
          exact (Entry.holds_congr (fun k hk => a2 k (h.closed still iS ne hk)) _).2 (m.fits i iS ne)
      · exact a4 i hi iS
    · have old := u w' ⟨m'.still, m'.self, fun j hj => m'.starts j (ST hj), fun j hj => m'.fits j (ST hj)⟩
      have f' : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w' (w' i) := fun i hi hS => m'.fits i hi fun c => hS (.inr (c ▸ xS))
      have y0 := m'.starts y yT
      obtain ⟨b1, b2, b3, b4⟩ := hW (w' y) y0
      have same := lines_unique down_series round (w := w') (w' := W (w' y))
        (by rintro i (rfl | hi)
            · exact b1.symm
            · rw [old i hi, b2 i hi]) m'.starts f' b4
      have yq : w' y = q := qu _ ⟨y0, (fix _).2 (by
        rw [← same d hd]
        have := m'.fits y yT yx
        rw [ey] at this
        exact this.symm)⟩
      rw [yq] at same
      exact same

/-! ## One part at a time

What `Slopes.java` does for each kind of line. Each part of a series is worked out from the parts before it. -/

/-- **Division** (`over`): what is left of the total, over what the side starts with. -/
theorem over_next [CommRing K] {a s t : K⟦X⟧} (h : a * s = t) (k : ℕ) :
    coeff 0 s * coeff k a = coeff k t - ∑ i ∈ Finset.range k, coeff (i + 1) s * coeff (k - (i + 1)) a := by
  rw [← h, mul_comm a s, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp

/-- **The side of a pair** (`side`), from `a * a = s * a - p`. The next part is multiplied by how far the two sides are apart. -/
theorem side_next [CommRing K] {a b s p : K⟦X⟧} (h : a + b = s) (h' : a * b = p) (k : ℕ) :
    (coeff 0 a + coeff 0 a - coeff 0 s) * coeff (k + 1) a = coeff (k + 1) s * coeff 0 a - coeff (k + 1) p
      + ∑ i ∈ Finset.range k, (coeff (i + 1) s - coeff (i + 1) a) * coeff (k - i) a := by
  have e1 : (s - a) * a = p := by rw [← h, ← h']; ring
  have e2 := congrArg (coeff (k + 1)) e1
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ] at e2
  simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, map_sub] at e2
  linear_combination -e2

/-- **An entry that mentions itself** (`itself`). Leave out the `k`-th part of `y`, and see what the definition comes back with there. That
is the miss, and the part is the miss over `1` less how much the definition follows. `w'` is where things go, and `w` is the same with the part of `y`
left out. -/
theorem loop_next [CommRing K] [CharZero K] {y d : ℕ} (hy : y ∉ S) (hN : N ⊆ S) (h : Lines e v N (insert y S) T) (hd : d ∈ T)
    {z : ℕ → K[ε]} (hz : Follows e v S y T z) (hv : ∀ i ∈ T, i ∉ insert y S → (e i).Holds v (v i))
    {w w' : ℕ → K⟦X⟧} (hw : ∀ i ∈ T, constantCoeff (w i) = v i)
    (fw : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w (w i)) (fw' : ∀ i ∈ T, i ∉ insert y S → (e i).Holds w' (w' i))
    (st : ∀ n ∈ N, w n = C (v n)) (same : ∀ i ∈ S, w' i = w i) (loop : w' y = w' d) {k : ℕ} (hk : 1 ≤ k)
    (before : ∀ j < k, coeff j (w y) = coeff j (w' y)) (out : coeff k (w y) = 0) :
    (1 - (z d).snd) * coeff k (w' y) = coeff k (w d) := by
  obtain ⟨c, hc⟩ : X ^ k ∣ w' y - w y := X_pow_dvd_iff.2 fun j hj => by rw [map_sub, before j hj, sub_self]
  have key := X_pow_dvd_iff.1 (loop_step hy hN h hz hv hw fw fw' st same hk (c := c) (by linear_combination hc) d hd) k (by omega)
  have at' : ∀ q : K⟦X⟧, coeff k (X ^ k * q) = constantCoeff q := fun q => by simpa using coeff_X_pow_mul q k 0
  have hc' := congrArg (coeff k) hc
  rw [map_sub, out, sub_zero, at'] at hc'
  rw [map_sub, map_add, at', map_mul, constantCoeff_C, ← hc', ← loop] at key
  linear_combination key

/-! ## Where it stops, and two that are worked out -/

/-- `y * y = under`, where `x` is line `0` and `under` may mention it: a pair on `4` and `5` with sum `0`. -/
def rootOf (under : Entry ℕ) : Book ℕ
  | 1 => .whole 0
  | 2 => under
  | 3 => .completed .split 1 2
  | 4 => .opened 1 3 5
  | 5 => .opened 1 3 4
  | _ => .blank

theorem rootOf_square [CommRing K] {under : Entry ℕ} {w : ℕ → K} (h : ∀ i ≠ 0, (rootOf under i).Holds w (w i)) : w 4 * w 4 = w 2 := by
  have h1 := h 1 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  simp only [rootOf, Entry.Holds, Int.cast_zero] at h1 h3 h4
  linear_combination w 4 * h4.1 - h4.2 - h3 + (w 4 - 1) * h1

/-- **Where two sides meet there may be no slope at all.** `y * y = x` cannot be moved from `x = 0`: no series fits. -/
theorem meet_none [Field K] : ¬ ∃ w : ℕ → K⟦X⟧, w 0 = X ∧ ∀ i ≠ 0, (rootOf (.defined 0) i).Holds w (w i) := by
  rintro ⟨w, w0, h⟩
  have sq := rootOf_square h
  have h2 : w 2 = w 0 := h 2 (by norm_num)
  rw [h2, w0] at sq
  have z : constantCoeff (w 4) = 0 := by
    have := congrArg constantCoeff sq
    rw [map_mul, constantCoeff_X] at this
    exact mul_self_eq_zero.1 this
  obtain ⟨q, hq⟩ := X_dvd_iff.2 z
  have := congrArg (coeff 1) sq
  rw [hq, show X * q * (X * q) = X ^ 2 * (q * q) by ring, coeff_one_X, coeff_X_pow_mul'] at this
  simp at this

/-- **And there may be two.** `y * y = x * x` can be moved from `x = 0` along `y = x` or along `y = -x`. So where sides meet, "not settled" is the right
thing to say, and "nothing fits" would not be. -/
theorem meet_two [Field K] [CharZero K] : ∃ w w' : ℕ → K⟦X⟧, w 4 ≠ w' 4 ∧
    Moved (rootOf (.closed .polarize 0 0)) (fun _ => (0 : K)) 0 ∅ Set.univ X w ∧
    Moved (rootOf (.closed .polarize 0 0)) (fun _ => (0 : K)) 0 ∅ Set.univ X w' := by
  let go : K⟦X⟧ → ℕ → K⟦X⟧ := fun r i => match i with
    | 0 => X | 2 => X * X | 3 => -(X * X) | 4 => r | 5 => -r | _ => 0
  have ok : ∀ r : K⟦X⟧, r * r = X * X → constantCoeff r = 0 → Moved (rootOf (.closed .polarize 0 0)) (fun _ => (0 : K)) 0 ∅ Set.univ X (go r) := by
    intro r hr r0
    refine ⟨fun _ h => h.elim, rfl, fun i _ => ?_, fun i _ ne => ?_⟩
    · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [go, r0]
    · rcases i with _ | _ | _ | _ | _ | _ | i
      · exact absurd rfl ne
      all_goals simp [go, rootOf, Entry.Holds, hr]
  refine ⟨go X, go (-X), fun c => ?_, ok _ rfl (by simp), ok _ (by ring) (by simp)⟩
  have := congrArg (coeff 1) (show (X : K⟦X⟧) = -X from c)
  rw [map_neg, coeff_one_X] at this
  exact two_ne_zero (α := K) (by linear_combination this)

/-- `y * y = x` at `x = 1`, from the side `y = 1`, does move simply, and its slope is `1/2`. -/
theorem root_slope : let v : ℕ → ℚ := fun i => match i with | 0 => 1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | _ => 0
    Simple (rootOf (.defined 0)) v 0 {1} (insert 4 (insert 5 (insert 3 (insert 2 (insert 0 {1}))))) ∧
      ∀ w, Moved (rootOf (.defined 0)) v 0 {1} (insert 4 (insert 5 (insert 3 (insert 2 (insert 0 {1}))))) (C 1 + X) w → coeff 1 (w 4) = 1 / 2 := by
  intro v
  constructor
  · refine .pair (.line (.line .start ?_ ?_ ?_) ?_ ?_ ?_) (s := 1) (p := 3) ?_ ?_ ?_ ?_ ?_ rfl rfl ?_
    all_goals simp [rootOf, Entry.mentions, Followed, v, Set.insert_subset_iff]
  · intro w m
    have h4 := m.fits 4 (by simp) (by norm_num)
    have h3 := m.fits 3 (by simp) (by norm_num)
    have h2 := m.fits 2 (by simp) (by norm_num)
    have h1 := m.fits 1 (by simp) (by norm_num)
    simp only [rootOf, Entry.Holds, Int.cast_zero] at h1 h2 h3 h4
    have := side_next h4.1 h4.2 0
    have s4 := m.starts 4 (by simp)
    have w3 : w 3 = -(C 1 + X) := by rw [← m.self, ← h2]; linear_combination h3 + h1
    simp only [h1, w3, coeff_zero_eq_constantCoeff_apply, s4, v] at this
    simp at this
    linarith

/-- `y = x + y * y`: line `1` is `y` and line `0` is `x`. -/
def tree : Book ℕ
  | 1 => .defined 3
  | 2 => .closed .polarize 1 1
  | 3 => .closed .split 0 2
  | _ => .blank

/-- A loop: `y = x + y * y` from `0`. It moves simply, and begins `x + x^2 + 2 * x^3`. -/
theorem tree_slopes : Simple tree (fun _ => (0 : ℚ)) 0 ∅ (insert 3 (insert 2 (insert 1 (insert 0 ∅)))) ∧
    ∀ w, Moved tree (fun _ => (0 : ℚ)) 0 ∅ (insert 3 (insert 2 (insert 1 (insert 0 ∅)))) X w →
      coeff 1 (w 1) = 1 ∧ coeff 2 (w 1) = 1 ∧ coeff 3 (w 1) = 2 := by
  constructor
  · refine .loop (S := insert 0 ∅) (y := 1) (d := 3) (z := fun i => if i = 1 then ε else 0) .start (by simp) rfl
      (.line (.line .none ?_ ?_ ?_) ?_ ?_ ?_) (by simp) ⟨?_, ?_, ?_, ?_⟩ ?_
    all_goals simp [tree, Entry.mentions, Followed, Entry.Holds, Set.insert_subset_iff]
  · intro w m
    have h1 := m.fits 1 (by simp) (by norm_num)
    have h2 := m.fits 2 (by simp) (by norm_num)
    have h3 := m.fits 3 (by simp) (by norm_num)
    have s1 := m.starts 1 (by simp)
    simp only [tree, Entry.Holds] at h1 h2 h3
    have y : w 1 = X + w 1 * w 1 := by rw [← h2, ← m.self, ← h3, h1]
    rw [← coeff_zero_eq_constantCoeff_apply] at s1
    have c1 := congrArg (coeff 1) y
    have c2 := congrArg (coeff 2) y
    have c3 := congrArg (coeff 3) y
    simp only [map_add, coeff_mul, coeff_X, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
      s1] at c1 c2 c3
    norm_num [s1] at c1 c2 c3
    rw [c1] at c2 c3
    norm_num at c2
    rw [c2] at c3
    norm_num at c3
    exact ⟨c1, c2, c3⟩

end Distinctions.Ledger.Slopes
