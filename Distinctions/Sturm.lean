import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

/-!
# Sturm's count

`RealRoots` in `cott-ledger` finds the real zeros of a polynomial by signs alone. It makes a list: the polynomial, its slope, and then remainders, each with its
sign turned. Along the list, the signs at a place change so many times.

* **Between two places the number of changes drops by the number of zeros there** (`sturm`), a repeated zero counted once. That is Sturm's theorem, which
  is known.
* Sizes above `0` do not matter, so nothing has to be divided by a part that may be `0` elsewhere (`rest_step`), and the list always ends (`chain_exists`).

The proof looks at one place at a time. The changes of sign, and the zeros passed so far, make up a number that stays the same near every place, and so
everywhere (`flat`). What all in the list share is taken out first (`Rem.out`), and that is where repeated zeros go.
-/

namespace Distinctions.Ledger.Sturm

open Polynomial Filter Topology

/-! ## Changes of sign -/

/-- Changes of sign along a list, where a `0` is passed over and `before` is the last sign that was not `0`. As in `RealRoots.java`. -/
def go : SignType → List SignType → ℕ
  | _, [] => 0
  | before, s :: t => (if s * before < 0 then 1 else 0) + go (if s = 0 then before else s) t

theorem go_cons (before s : SignType) (t : List SignType) :
    go before (s :: t) = (if s * before < 0 then 1 else 0) + go (if s = 0 then before else s) t := rfl

/-- The signs of some polynomials at a place. -/
noncomputable def signs (l : List ℝ[X]) (x : ℝ) : List SignType := l.map fun f => SignType.sign (f.eval x)

/-- `changes` in `RealRoots.java`. -/
noncomputable def changes (l : List ℝ[X]) (x : ℝ) : ℕ := go 0 (signs l x)

/-- Turning every sign over changes nothing, nor does anything that is not `0`. -/
theorem go_mul {γ : SignType} (hγ : γ ≠ 0) (s : SignType) (l : List SignType) : go (γ * s) (l.map (γ * ·)) = go s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    have e1 : ∀ γ s a : SignType, γ ≠ 0 → (γ * a * (γ * s) < 0 ↔ a * s < 0) := by decide
    have e2 : ∀ γ s a : SignType, γ ≠ 0 → (if γ * a = 0 then γ * s else γ * a) = γ * (if a = 0 then s else a) := by decide
    simp only [List.map_cons, go, e1 γ s a hγ, e2 γ s a hγ, ih]

/-! ## Near one place -/

/-- At `r` the first is not `0`, and wherever one is `0` those beside it have opposite signs. -/
inductive Fine (r : ℝ) : List ℝ[X] → Prop
  | one {b : ℝ[X]} (hb : b.eval r ≠ 0) : Fine r [b]
  | step {b c : ℝ[X]} {t : List ℝ[X]} (hb : b.eval r ≠ 0) (h : Fine r (c :: t)) : Fine r (b :: c :: t)
  | skip {b c d : ℝ[X]} {t : List ℝ[X]} (hc : c.eval r = 0) (hbd : b.eval r * d.eval r < 0) (h : Fine r (d :: t)) : Fine r (b :: c :: d :: t)

theorem sign_near {b : ℝ[X]} {r : ℝ} (hb : b.eval r ≠ 0) : ∀ᶠ x in 𝓝 r, SignType.sign (b.eval x) = SignType.sign (b.eval r) := by
  rcases lt_or_gt_of_ne hb with h | h
  · filter_upwards [b.continuous.continuousAt.eventually_lt_const h] with x hx
    rw [sign_neg hx, sign_neg h]
  · filter_upwards [b.continuous.continuousAt.eventually_const_lt h] with x hx
    rw [sign_pos hx, sign_pos h]

/-- **Then the changes of sign stay the same near `r`**, whatever came before. -/
theorem Fine.near {r : ℝ} {l : List ℝ[X]} (h : Fine r l) : ∀ᶠ x in 𝓝 r, ∀ s, go s (signs l x) = go s (signs l r) := by
  induction h with
  | one hb =>
    filter_upwards [sign_near hb] with x hx s
    simp [signs, hx]
  | @step b c t hb h ih =>
    filter_upwards [sign_near hb, ih] with x hx hi s
    simp only [signs, List.map_cons] at hi ⊢
    rw [go_cons s (SignType.sign (b.eval x)), go_cons s (SignType.sign (b.eval r)), hx, hi]
  | @skip b c d t hc hbd h ih =>
    have hb : b.eval r ≠ 0 := fun e => by simp [e] at hbd
    have opp : SignType.sign (b.eval r) * SignType.sign (d.eval r) = -1 := by rw [← sign_mul, sign_neg hbd]
    filter_upwards [sign_near hb, ih] with x hx hi s
    simp only [signs, List.map_cons] at hi ⊢
    rw [go, go, hi, hx, hc, sign_zero]
    simp only [go]
    generalize SignType.sign (c.eval x) = τ
    generalize SignType.sign (b.eval r) = β at opp ⊢
    generalize SignType.sign (d.eval r) = δ at opp ⊢
    generalize List.map _ t = u
    rcases β with _ | _ | _ <;> rcases δ with _ | _ | _ <;> first | (exact absurd opp (by decide)) | skip
    all_goals rcases τ with _ | _ | _ <;> simp

/-! ## Lists of remainders -/

/-- Each is a remainder of the two before it with its sign turned, at any size that is not `0` or turned over. The last divides the one before it. -/
inductive Rem : List ℝ[X] → Prop
  | last {a b : ℝ[X]} (hb : b ≠ 0) (h : b ∣ a) : Rem [a, b]
  | next {a b c q : ℝ[X]} {t : List ℝ[X]} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : C α * a = q * b - C β * c) (hr : Rem (b :: c :: t)) :
      Rem (a :: b :: c :: t)

/-- The same where the last is `1`. -/
inductive Rem1 : List ℝ[X] → Prop
  | last {a : ℝ[X]} : Rem1 [a, 1]
  | next {a b c q : ℝ[X]} {t : List ℝ[X]} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : C α * a = q * b - C β * c) (hr : Rem1 (b :: c :: t)) :
      Rem1 (a :: b :: c :: t)

/-- The last one can be taken out of all of them. -/
theorem Rem.out {l : List ℝ[X]} (h : Rem l) : ∃ g ≠ 0, ∃ l', Rem1 l' ∧ l = l'.map (g * ·) := by
  induction h with
  | @last a b hb h =>
    obtain ⟨q, rfl⟩ := h
    exact ⟨b, hb, [q, 1], .last, by simp⟩
  | @next a b c q t α β hα hβ h _ ih =>
    obtain ⟨g, g0, l', hl, e⟩ := ih
    match l', hl, e with
    | b' :: c' :: t', hl, e =>
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have u : C (α⁻¹) * C α = (1 : ℝ[X]) := by rw [← C_mul, inv_mul_cancel₀ hα.ne', C_1]
      refine ⟨g, g0, (C α⁻¹ * (q * b' - C β * c')) :: b' :: c' :: t', .next hα hβ (q := q) ?_ hl, ?_⟩
      · linear_combination (q * b' - C β * c') * u
      · simp only [List.map_cons, List.cons.injEq, and_true]
        linear_combination -a * u + C α⁻¹ * h

theorem Rem1.fine {a b : ℝ[X]} {t : List ℝ[X]} (h : Rem1 (a :: b :: t)) (r : ℝ) :
    (a.eval r ≠ 0 → Fine r (a :: b :: t)) ∧ (b.eval r ≠ 0 → Fine r (b :: t)) ∧ (a.eval r = 0 → b.eval r ≠ 0) := by
  induction t generalizing a b with
  | nil =>
    cases h
    have one : (1 : ℝ[X]).eval r ≠ 0 := by simp
    exact ⟨fun ha => .step ha (.one one), fun _ => .one one, fun _ => one⟩
  | cons c t ih =>
    cases h with
    | @next _ _ _ q _ α β hα hβ h hr =>
      obtain ⟨i1, i2, i3⟩ := ih hr
      have e := congrArg (eval r) h
      simp only [eval_mul, eval_sub, eval_C] at e
      refine ⟨fun ha => ?_, i1, fun ha hb => i3 hb ?_⟩
      · by_cases hb : b.eval r = 0
        · refine .skip hb ?_ (i2 (i3 hb))
          rw [hb, mul_zero, zero_sub] at e
          have : 0 < c.eval r ^ 2 := by have := i3 hb; positivity
          have e' : α * (a.eval r * c.eval r) = -(β * c.eval r ^ 2) := by linear_combination c.eval r * e
          by_contra n
          nlinarith [mul_nonneg hα.le (not_lt.1 n), mul_pos hβ this]
        · exact .step ha (i1 hb)
      · rw [ha, hb, mul_zero, mul_zero, zero_sub, eq_comm, neg_eq_zero] at e
        exact (mul_eq_zero.1 e).resolve_left hβ.ne'

/-! ## All the way along -/

/-- The zeros up to `x`, each once. -/
noncomputable def upTo (a : ℝ[X]) (x : ℝ) : Finset ℝ := a.roots.toFinset.filter (· ≤ x)

theorem upTo_near (a : ℝ[X]) (r : ℝ) : ∀ᶠ x in 𝓝 r, (r ≤ x → upTo a x = upTo a r) ∧ (x < r → upTo a x = (upTo a r).erase r) := by
  have each : ∀ᶠ x in 𝓝 r, ∀ ρ ∈ a.roots.toFinset, ρ ≠ r → (ρ ≤ x ↔ ρ ≤ r) := by
    rw [eventually_all_finset]
    intro ρ _
    rcases lt_trichotomy ρ r with h | h | h
    · filter_upwards [lt_mem_nhds h] with x hx _
      exact ⟨fun _ => h.le, fun _ => hx.le⟩
    · exact .of_forall fun _ c => absurd h c
    · filter_upwards [gt_mem_nhds h] with x hx _
      exact ⟨fun c => absurd (c.trans_lt hx) (lt_irrefl _), fun c => absurd (c.trans_lt h) (lt_irrefl _)⟩
  filter_upwards [each] with x hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Finset.filter_congr fun ρ hρ => ?_
    by_cases e : ρ = r
    · simp [e, h]
    · exact hx ρ hρ e
  · ext ρ
    simp only [upTo, Finset.mem_filter, Finset.mem_erase]
    by_cases e : ρ = r
    · simp [e, h]
    · constructor
      · exact fun ⟨h1, h2⟩ => ⟨e, h1, (hx ρ h1 e).1 h2⟩
      · exact fun ⟨_, h1, h2⟩ => ⟨h1, (hx ρ h1 e).2 h2⟩

/-- **The changes of sign and the zeros passed make up one number that never changes**, if the first two go from opposite signs to the same sign at each
zero of the first. -/
theorem flat {a b : ℝ[X]} {t : List ℝ[X]} (h : Rem1 (a :: b :: t)) (a0 : a ≠ 0)
    (cross : ∀ r, a.eval r = 0 → ∃ H : ℝ[X], a = (X - C r) * H ∧ 0 < H.eval r * b.eval r) (x y : ℝ) :
    changes (a :: b :: t) x + (upTo a x).card = changes (a :: b :: t) y + (upTo a y).card := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun x => changes (a :: b :: t) x + (upTo a x).card)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun r => ?_) x y
  obtain ⟨f1, f2, f3⟩ := h.fine r
  by_cases ha : a.eval r = 0
  · obtain ⟨H, hH, pos⟩ := cross r ha
    have posH : ∀ᶠ x in 𝓝 r, 0 < H.eval x * b.eval r :=
      ((H.continuous.mul continuous_const).continuousAt (x := r)).eventually_const_lt pos
    have hb := f3 ha
    have mem : r ∈ upTo a r := by simp [upTo, a0, ha]
    filter_upwards [(f2 hb).near, posH, upTo_near a r] with x hx hp ⟨u1, u2⟩
    have ax : a.eval x = (x - r) * H.eval x := by
      conv_lhs => rw [hH]
      simp
    have sb : SignType.sign (b.eval r) ≠ 0 := by simpa using hb
    -- the changes at `x`, by the sign there of `a`
    have step : changes (a :: b :: t) x = (if SignType.sign (b.eval r * a.eval x) < 0 then 1 else 0) + changes (a :: b :: t) r := by
      simp only [changes, signs, List.map_cons, go, ha, sign_zero, mul_zero, lt_irrefl, if_false, if_true, zero_add]
      have := hx (if SignType.sign (a.eval x) = 0 then 0 else SignType.sign (a.eval x))
      simp only [signs, List.map_cons, go] at this
      rw [this, sign_mul]
      have e : ∀ s : SignType, (if s = 0 then 0 else s) = s := by decide
      simp only [e, if_neg sb]
    rcases lt_trichotomy x r with lt | rfl | gt
    · have neg : b.eval r * a.eval x < 0 := by
        rw [ax, show b.eval r * ((x - r) * H.eval x) = (x - r) * (H.eval x * b.eval r) by ring]
        exact mul_neg_of_neg_of_pos (by linarith) hp
      have card := Finset.card_erase_add_one mem
      rw [step, sign_neg neg, u2 lt, if_pos (by decide)]
      omega
    · rfl
    · have pos' : 0 < b.eval r * a.eval x := by
        rw [ax, show b.eval r * ((x - r) * H.eval x) = (x - r) * (H.eval x * b.eval r) by ring]
        exact mul_pos (by linarith) hp
      rw [step, sign_pos pos', u1 gt.le, if_neg (by decide), zero_add]
  · filter_upwards [(f1 ha).near, upTo_near a r] with x hx ⟨u1, u2⟩
    have : upTo a x = upTo a r := by
      rcases le_or_gt r x with h | h
      · exact u1 h
      · rw [u2 h, Finset.erase_eq_of_notMem]; simp [upTo, ha]
    rw [this]
    exact congrArg (· + _) (hx 0)

/-! ## A polynomial and its slope -/

/-- What `RealRoots.java` makes from `p`: first `p`, then its slope, then remainders. Sizes above `0` do not matter. -/
structure Chain (p f : ℝ[X]) (t : List ℝ[X]) : Prop where
  ne : p ≠ 0
  slope : ∃ c, 0 < c ∧ f = C c * derivative p
  rem : Rem (p :: f :: t)

/-- With what they share taken out, a zero of `p` is a zero once, and there the first two go from opposite signs to the same. -/
theorem crossing {g a b : ℝ[X]} (g0 : g ≠ 0) {c : ℝ} (hc : 0 < c) (h : g * b = C c * derivative (g * a)) {r : ℝ} (hr : (g * a).eval r = 0)
    (not : a.eval r = 0 → b.eval r ≠ 0) : ∃ H : ℝ[X], a = (X - C r) * H ∧ 0 < H.eval r * b.eval r := by
  obtain ⟨G, hG, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g g0 r
  generalize g.rootMultiplicity r = k at hG
  have G0 : G.eval r ≠ 0 := fun e => nd (dvd_iff_isRoot.2 e)
  have pk : ∀ n : ℕ, (X - C r) ^ n ≠ 0 := fun n => pow_ne_zero n (X_sub_C_ne_zero r)
  have ar : a.eval r = 0 := by
    rcases k with _ | k
    · rw [eval_mul, hG, pow_zero, one_mul] at hr
      exact (mul_eq_zero.1 hr).resolve_left G0
    · have e : (X - C r) * (G * b) = C c * ((C ((k : ℝ) + 1) * G + (X - C r) * derivative G) * a + (X - C r) * G * derivative a) := by
        refine mul_left_cancel₀ (pk k) ?_
        rw [hG] at h
        simp only [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at h
        push_cast at h
        linear_combination h
      have := congrArg (eval r) e
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_add, add_zero] at this
      have k0 : (k : ℝ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hc.ne')).resolve_left (mul_ne_zero k0 G0)
  obtain ⟨H, hH⟩ := dvd_iff_isRoot.2 ar
  refine ⟨H, hH, ?_⟩
  have e : G * b = C c * (C ((k : ℝ) + 1) * G * H + (X - C r) * (derivative G * H + G * derivative H)) := by
    refine mul_left_cancel₀ (pk k) ?_
    rw [hG, hH] at h
    rw [show (X - C r) ^ k * G * ((X - C r) * H) = (X - C r) ^ (k + 1) * (G * H) by ring] at h
    simp only [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at h
    push_cast at h
    linear_combination h
  have := congrArg (eval r) e
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_add, add_zero] at this
  have br : b.eval r = c * (k + 1) * H.eval r := mul_left_cancel₀ G0 (by linear_combination this)
  have H0 : H.eval r ≠ 0 := fun z => not ar (by rw [br, z, mul_zero])
  rw [br, show H.eval r * (c * (k + 1) * H.eval r) = c * (k + 1) * H.eval r ^ 2 by ring]
  positivity

variable {p f : ℝ[X]} {t : List ℝ[X]}

/-- **Sturm's theorem.** Along the list, the changes of sign drop by one at each zero of `p`, however often it is repeated. So between two places that are
not zeros, their difference is how many zeros there are. -/
theorem sturm (h : Chain p f t) {x y : ℝ} (xy : x ≤ y) (hx : p.eval x ≠ 0) (hy : p.eval y ≠ 0) :
    changes (p :: f :: t) x = changes (p :: f :: t) y + (p.roots.toFinset.filter fun r => x < r ∧ r < y).card := by
  obtain ⟨g, g0, l', hl, e⟩ := h.rem.out
  match l', hl, e with
  | a :: b :: t', hl, e =>
    have e' := e
    simp only [List.map_cons, List.cons.injEq] at e'
    obtain ⟨ea, eb, -⟩ := e'
    obtain ⟨c, hc, hf⟩ := h.slope
    have a0 : a ≠ 0 := fun z => h.ne (by rw [ea, z, mul_zero])
    have key : ∀ r, p.eval r = 0 → ∃ H : ℝ[X], a = (X - C r) * H ∧ 0 < H.eval r * b.eval r := fun r hr =>
      crossing g0 hc (by rw [← eb, ← ea, hf]) (by rwa [← ea]) (hl.fine r).2.2
    have roots : ∀ r, a.eval r = 0 ↔ p.eval r = 0 := fun r => by
      refine ⟨fun z => by rw [ea, eval_mul, z, mul_zero], fun z => ?_⟩
      obtain ⟨H, hH, -⟩ := key r z
      rw [hH]; simp
    have same : ∀ z, p.eval z ≠ 0 → changes (p :: f :: t) z = changes (a :: b :: t') z := fun z hz => by
      have gz : SignType.sign (g.eval z) ≠ 0 := by
        rw [ea, eval_mul] at hz; simpa using left_ne_zero_of_mul hz
      have turn := go_mul gz 0 (signs (a :: b :: t') z)
      rw [mul_zero] at turn
      rw [changes, e, changes, ← turn]
      congr 1
      simp only [signs, List.map_map]
      exact List.map_congr_left fun q _ => by simp [sign_mul]
    have fl := flat hl a0 (fun r hr => key r ((roots r).1 hr)) x y
    rw [same x hx, same y hy]
    have split : upTo a y = upTo a x ∪ p.roots.toFinset.filter fun r => x < r ∧ r < y := by
      ext r
      simp only [upTo, Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset, mem_roots a0, mem_roots h.ne, IsRoot, roots]
      constructor
      · rintro ⟨r0, ry⟩
        rcases le_or_gt r x with c | c
        · exact .inl ⟨r0, c⟩
        · exact .inr ⟨r0, c, lt_of_le_of_ne ry fun c => hy (c ▸ r0)⟩
      · rintro (⟨r0, c⟩ | ⟨r0, -, c⟩)
        · exact ⟨r0, c.trans xy⟩
        · exact ⟨r0, c.le⟩
    have dis : Disjoint (upTo a x) (p.roots.toFinset.filter fun r => x < r ∧ r < y) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      exact absurd (Finset.mem_filter.1 h1).2 (not_le.2 (Finset.mem_filter.1 h2).2.1)
    rw [split, Finset.card_union_of_disjoint dis] at fl
    omega

/-! ## Such lists can be made -/

/-- **One step of `rest` in `RealRoots.java`.** Nothing is divided by what stands in front. All is multiplied by its square instead, which is above `0`,
so signs are kept, and what is left gets smaller. -/
theorem rest_step {a b o q : ℝ[X]} {α : ℝ} (hα : 0 < α) (h : C α * a = q * b + o) (hb : b ≠ 0) (ho : o ≠ 0) (le : b.natDegree ≤ o.natDegree) :
    let o' := C (b.leadingCoeff ^ 2) * o - C (o.leadingCoeff * b.leadingCoeff) * X ^ (o.natDegree - b.natDegree) * b
    0 < b.leadingCoeff ^ 2 * α ∧ o'.degree < o.degree ∧
      C (b.leadingCoeff ^ 2 * α) * a =
        (C (b.leadingCoeff ^ 2) * q + C (o.leadingCoeff * b.leadingCoeff) * X ^ (o.natDegree - b.natDegree)) * b + o' := by
  intro o'
  have lb := leadingCoeff_ne_zero.2 hb
  have lo := leadingCoeff_ne_zero.2 ho
  have d1 : (C (b.leadingCoeff ^ 2) * o).degree = o.degree := degree_C_mul (pow_ne_zero 2 lb)
  have d2 : (C (o.leadingCoeff * b.leadingCoeff) * X ^ (o.natDegree - b.natDegree) * b).degree = o.degree := by
    rw [degree_mul, degree_C_mul_X_pow _ (mul_ne_zero lo lb), degree_eq_natDegree hb, degree_eq_natDegree ho]
    exact_mod_cast Nat.sub_add_cancel le
  refine ⟨by positivity, ?_, by simp only [o', C_mul]; linear_combination C (b.leadingCoeff ^ 2) * h⟩
  rw [← d1]
  refine degree_sub_lt_left (d1.trans d2.symm) (mul_ne_zero (C_ne_zero.2 (pow_ne_zero 2 lb)) ho) ?_
  simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  ring

theorem rem_exists {b : ℝ[X]} (hb : b ≠ 0) (a : ℝ[X]) : ∃ t, Rem (a :: b :: t) := by
  induction hn : b.degree using WellFoundedLT.induction generalizing a b with
  | _ n ih =>
    by_cases h : b ∣ a
    · exact ⟨[], .last hb h⟩
    · have c0 : -(a % b) ≠ 0 := neg_ne_zero.2 fun e => h (EuclideanDomain.mod_eq_zero.1 e)
      obtain ⟨t, ht⟩ := ih _ (by rw [degree_neg, ← hn]; exact degree_mod_lt a hb) c0 b rfl
      exact ⟨_, .next one_pos one_pos (q := a / b) (by rw [C_1]; linear_combination -(EuclideanDomain.div_add_mod a b)) ht⟩

/-- **Every polynomial with an `x` in it has such a list.** -/
theorem chain_exists {p : ℝ[X]} (hp : 0 < p.natDegree) : ∃ t, Chain p (derivative p) t := by
  have p0 : p ≠ 0 := fun e => by simp [e] at hp
  have d0 : derivative p ≠ 0 := fun e => hp.ne' (derivative_eq_zero.1 e)
  obtain ⟨t, ht⟩ := rem_exists d0 p
  exact ⟨t, p0, ⟨1, one_pos, by simp⟩, ht⟩

end Distinctions.Ledger.Sturm
