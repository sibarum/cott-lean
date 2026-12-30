import Distinctions.Links
import Distinctions.Reach
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Switching from one probe to another

A probe is a node. It sees a value at another node by bringing it to itself along a walk of links (`Links.lean`), and a link is a step past `+` and `×` constraints: an
invertible table of two by two. Loops of links need not close.

**The rule** (`switch`, `switch_twice`, `back_again`): to change from one probe to another, name a walk between them and carry everything along it. Changes made one after the other are
one change, along both walks. Going back another way does not undo it: what is left is a loop, and it is the same for every probe up to a change of names (`loop_seen`).

**What agrees, and when.**

* *Do these two match, compared along this walk?* All probes agree, whatever the loops do (`match_agree`).
* *How often?* needs more. The odds of a value are shared with its opposite, so a probe has to know which value is the opposite. An opposite is a step `J` with `J² = −1`, up to its sign
  (`Opp`): no value is its own opposite. **Every node can be given one, so that all links agree on them, exactly when each node has an opposite that every loop through it keeps**
  (`opposites_iff`). Then all probes find the same odds along the same walk (`odds_agree`).
* If each probe brings both things to itself instead, it compares along a walk through itself. Two walks give the same odds for all values only if their steps are the same up to size
  (`same_walk_iff`).

**A loop chooses the opposite, or forbids it.**

* A loop that no ordinary number fits keeps exactly one opposite (`loop_chooses`).
* A loop that an ordinary number does fit keeps none, unless it leaves every value alone or its two routes add to `0` (`loop_forbids`).
* For `x + y = s`, `x × y = p`: one opposite if `s² < 4 p` (`sum_product_chooses`). With `0` and `1`, the loop that gives `i`, it is `p/q ↦ −q/p` (`zero_one`), the opposite that
  `Chains.lean` starts from. With `5` and `6`, which `2` and `3` fit, there is none (`five_six`).

**What this does not do.** It does not give the squared rule. Any rule that depends only on the share of squares passes, so a power other than `2` does too (`any_rule`). The agreement
that forces the square is another one: that the two *ends* give the same odds whichever is asked first (`EitherOrder.lean`).

Assumed: ports hold real numbers, a link is an invertible table, and an opposite is one too. `J² = −1` fixes its size.
-/

namespace Distinctions.Probes

open Matrix Distinctions.Links

abbrev Step := GL (Fin 2) ℝ
abbrev Table := Matrix (Fin 2) (Fin 2) ℝ
abbrev Val := Fin 2 → ℝ

variable {N L : Type*}

/-! ## The rule -/

section
variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {G : Net N L Γ} {a b c n : N} {g h s : Γ}

/-- **Switching probes**: what `a` sees along `g`, `b` sees along the walk that goes on to `b`. -/
theorem switch (w : Walk G n a g) (v : Walk G a b s) (x : X) : Walk G n b (s * g) ∧ (s * g) • x = s • (g • x) := ⟨w.trans v, mul_smul ..⟩

/-- **Two changes are one**, along both walks. -/
theorem switch_twice (v : Walk G a b s) (v' : Walk G b c h) (x : X) : Walk G a c (h * s) ∧ h • (s • x) = (h * s) • x := ⟨v.trans v', (mul_smul ..).symm⟩

/-- **Going back another way leaves a loop.** -/
theorem back_again (v : Walk G a b s) (v' : Walk G a b h) (x : X) : Walk G a a (h⁻¹ * s) ∧ h⁻¹ • (s • x) = (h⁻¹ * s) • x := ⟨v.trans v'.symm, (mul_smul ..).symm⟩

/-- Another probe sees the same loop with other names. -/
theorem loop_seen (l : Walk G a a g) (v : Walk G a b s) : Walk G b b (s * g * s⁻¹) := by
  rw [mul_assoc]; exact (v.symm.trans l).trans v

/-- **All probes agree on a match along a named walk** `h` from `b` to `c`, however they bring the two to themselves. -/
theorem match_agree (x y : X) : (g * h) • x = g • y ↔ h • x = y := by rw [mul_smul, smul_left_cancel_iff]
end

/-! ## Opposites -/

/-- The step `J`, seen after the step `g`. -/
def seen (g : Step) (J : Table) : Table := g.1 * J * g⁻¹.1

theorem inv_left (g : Step) : g⁻¹.1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
theorem inv_right (g : Step) : g.1 * g⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl

theorem seen_sq (g : Step) {J : Table} (h : J * J = -1) : seen g J * seen g J = -1 := by
  calc g.1 * J * g⁻¹.1 * (g.1 * J * g⁻¹.1) = g.1 * J * (g⁻¹.1 * g.1) * J * g⁻¹.1 := by simp only [Matrix.mul_assoc]
    _ = g.1 * (J * J) * g⁻¹.1 := by rw [inv_left]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = -1 := by rw [h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, inv_right]

theorem seen_neg (g : Step) (J : Table) : seen g (-J) = -seen g J := by simp [seen]

theorem seen_mul (g h : Step) (J : Table) : seen (g * h) J = seen g (seen h J) := by
  simp only [seen, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem seen_one (J : Table) : seen 1 J = J := by simp [seen]

/-- An opposite: a step that done twice is `−1`. Its sign is not a fact, since it does not change which value is the opposite. -/
def Opp := {s : Set Table // ∃ J, J * J = -1 ∧ s = {J, -J}}

/-- The opposite that `J` gives. -/
def Opp.of (J : Table) (h : J * J = -1) : Opp := ⟨{J, -J}, J, h, rfl⟩

theorem image_pair (g : Step) (J : Table) : seen g '' {J, -J} = {seen g J, -seen g J} := by rw [Set.image_pair, seen_neg]

instance : MulAction Step Opp where
  smul g s := ⟨seen g '' s.1, by obtain ⟨J, h, e⟩ := s.2; exact ⟨_, seen_sq g h, by rw [e, image_pair]⟩⟩
  one_smul s := Subtype.ext (by change seen 1 '' s.1 = s.1; rw [show seen 1 = id from funext seen_one, Set.image_id])
  mul_smul g h s := Subtype.ext (by
    change seen (g * h) '' s.1 = seen g '' (seen h '' s.1)
    rw [Set.image_image]; exact Set.image_congr fun J _ => seen_mul g h J)

theorem smul_of (g : Step) (J : Table) (h : J * J = -1) : g • Opp.of J h = Opp.of (seen g J) (seen_sq g h) := Subtype.ext (image_pair g J)

theorem of_eq {J K : Table} (hJ : J * J = -1) (hK : K * K = -1) : Opp.of J hJ = Opp.of K hK ↔ J = K ∨ J = -K := by
  constructor
  · intro h
    have e : ({J, -J} : Set Table) = {K, -K} := congrArg Subtype.val h
    simpa using (e ▸ Set.mem_insert J {-J} : J ∈ ({K, -K} : Set Table))
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (by change ({-K, - -K} : Set Table) = {K, -K}; rw [neg_neg, Set.pair_comm])

/-- **All links can agree on which value is the opposite exactly when, at each node, every loop keeps one.** -/
theorem opposites_iff (G : Net N L Step) : (∃ f : N → Opp, Meets G f) ↔ ∀ n, ∃ o : Opp, ∀ g, Walk G n n g → g • o = o := labels_iff

/-- A step keeps an opposite when the two can be done in either order, up to the sign. -/
theorem keeps_iff (g : Step) {J : Table} (h : J * J = -1) : g • Opp.of J h = Opp.of J h ↔ g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1) := by
  have key : ∀ K : Table, seen g J = K ↔ g.1 * J = K * g.1 := fun K => by
    constructor
    · rintro rfl; rw [seen, Matrix.mul_assoc _ g⁻¹.1, inv_left, Matrix.mul_one]
    · intro e; rw [seen, e, Matrix.mul_assoc, inv_right, Matrix.mul_one]
  rw [smul_of, of_eq, key, key, Matrix.neg_mul]

/-! ## Odds -/

/-- What a shared port reads. -/
def cross (u v : Val) : ℝ := u 0 * v 1 - u 1 * v 0

theorem cross_step (M : Table) (u v : Val) : cross (M *ᵥ u) (M *ᵥ v) = M.det * cross u v := by
  simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- The share of squares, for any opposite. -/
noncomputable def share (J : Table) (u v : Val) : ℝ := cross u v ^ 2 / (cross u (J *ᵥ u) * cross v (J *ᵥ v))

theorem share_neg (J : Table) (u v : Val) : share (-J) u v = share J u v := by
  have h : ∀ u, cross u (-J *ᵥ u) = -cross u (J *ᵥ u) := fun u => by rw [Matrix.neg_mulVec]; simp [cross]; ring
  rw [share, h, h, neg_mul_neg, share]

/-- **Carrying everything changes no odds.** -/
theorem share_seen (g : Step) (J : Table) (u v : Val) : share (seen g J) (g.1 *ᵥ u) (g.1 *ᵥ v) = share J u v := by
  have d : g.1.det ≠ 0 := (g.1.isUnit_iff_isUnit_det.1 g.isUnit).ne_zero
  have h : ∀ u, seen g J *ᵥ (g.1 *ᵥ u) = g.1 *ᵥ (J *ᵥ u) := fun u => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, seen, Matrix.mul_assoc _ g⁻¹.1, inv_left, Matrix.mul_one]
  rw [share, h, h, cross_step, cross_step, cross_step, share]
  rw [show (g.1.det * cross u v) ^ 2 = g.1.det ^ 2 * cross u v ^ 2 by ring,
    show g.1.det * cross u (J *ᵥ u) * (g.1.det * cross v (J *ᵥ v)) = g.1.det ^ 2 * (cross u (J *ᵥ u) * cross v (J *ᵥ v)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 d)]

/-- The odds, for an opposite whose sign is not known. -/
noncomputable def odds (o : Opp) (u v : Val) : ℝ := share o.2.choose u v

theorem odds_of (J : Table) (h : J * J = -1) (u v : Val) : odds (Opp.of J h) u v = share J u v := by
  obtain ⟨k, e⟩ := (Opp.of J h).2.choose_spec
  rcases (of_eq h k).1 (Subtype.ext e) with e | e
  · exact (congrArg (fun K => share K u v) e).symm
  · have e' := congrArg Neg.neg e
    rw [neg_neg] at e'
    exact (congrArg (fun K => share K u v) e').symm.trans (share_neg J u v)

theorem odds_step (g : Step) (o : Opp) (u v : Val) : odds (g • o) (g.1 *ᵥ u) (g.1 *ᵥ v) = odds o u v := by
  obtain ⟨s, J, h, rfl⟩ := o
  change odds (g • Opp.of J h) _ _ = odds (Opp.of J h) _ _
  rw [smul_of, odds_of, odds_of, share_seen]

/-- **All probes find the same odds along a named walk.** `x` is at `b` and `y` at `c`, `r` is the walk they are compared along, and the probe `p` brings both to itself by any walk `g`. -/
theorem odds_agree {G : Net N L Step} {f : N → Opp} (hf : Meets G f) {c p : N} {g : Step} (w : Walk G c p g) (r : Step) (x y : Val) :
    odds (f p) ((g * r).1 *ᵥ x) (g.1 *ᵥ y) = odds (f c) (r.1 *ᵥ x) y := by
  rw [hf.walk w, Units.val_mul, ← Matrix.mulVec_mulVec, odds_step]

/-- So does any other rule that depends on the share only. **This agreement does not choose the square.** -/
theorem any_rule {G : Net N L Step} {f : N → Opp} (hf : Meets G f) {c p : N} {g : Step} (w : Walk G c p g) (r : Step) (x y : Val) (F : ℝ → ℝ) :
    F (odds (f p) ((g * r).1 *ᵥ x) (g.1 *ᵥ y)) = F (odds (f c) (r.1 *ᵥ x) y) := by rw [odds_agree hf w]

/-- **A probe that brings both to itself compares them along the walk through itself.** -/
theorem through_probe {G : Net N L Step} {f : N → Opp} (hf : Meets G f) {b c p : N} {g h : Step} (w : Walk G b p g) (w' : Walk G c p h) (x y : Val) :
    Walk G b c (h⁻¹ * g) ∧ odds (f p) (g.1 *ᵥ x) (h.1 *ᵥ y) = odds (f c) ((h⁻¹ * g).1 *ᵥ x) y :=
  ⟨w.trans w'.symm, by rw [← odds_agree hf w', mul_inv_cancel_left]⟩

theorem opp_entries {J : Table} (h : J * J = -1) : J 0 0 * J 0 0 + J 0 1 * J 1 0 = -1 ∧ J 0 0 + J 1 1 = 0 := by
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b
  refine ⟨a, ?_⟩
  by_contra t
  have b' : J 0 1 = 0 := (mul_eq_zero.1 (show J 0 1 * (J 0 0 + J 1 1) = 0 by linear_combination b)).resolve_right t
  rw [b'] at a; nlinarith [sq_nonneg (J 0 0)]

theorem cross_opp {J : Table} (h : J * J = -1) {u : Val} (hu : u ≠ 0) : cross u (J *ᵥ u) ≠ 0 := by
  obtain ⟨a, t⟩ := opp_entries h
  intro e
  simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  have c0 : J 1 0 ≠ 0 := fun c0 => by rw [c0] at a; nlinarith [sq_nonneg (J 0 0)]
  have k : (J 1 0 * u 0 - J 0 0 * u 1) ^ 2 + u 1 ^ 2 = 0 := by linear_combination J 1 0 * e + u 1 ^ 2 * a - J 1 0 * u 0 * u 1 * t
  have u1 : u 1 = 0 := by nlinarith [sq_nonneg (J 1 0 * u 0 - J 0 0 * u 1), sq_nonneg (u 1)]
  have u0 : u 0 = 0 := by
    rw [u1] at k
    have : J 1 0 * u 0 = 0 := by nlinarith [sq_nonneg (J 1 0 * u 0)]
    exact (mul_eq_zero.1 this).resolve_left c0
  exact hu (by ext i; fin_cases i <;> simp [u0, u1])

/-- **Two walks give the same odds for all values only if they are the same step, up to size.** -/
theorem same_walk_iff (o : Opp) (r r' : Step) : (∀ x y, x ≠ 0 → y ≠ 0 → odds o (r.1 *ᵥ x) y = odds o (r'.1 *ᵥ x) y) ↔ ∃ l : ℝ, r'.1 = l • r.1 := by
  obtain ⟨s, J, h, rfl⟩ := o
  change (∀ x y, x ≠ 0 → y ≠ 0 → odds (Opp.of J h) _ y = odds (Opp.of J h) _ y) ↔ _
  simp only [odds_of]
  have ne : ∀ (g : Step) {x : Val}, x ≠ 0 → g.1 *ᵥ x ≠ 0 := fun g x hx e => hx (by
    have := congrArg (g⁻¹.1 *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec, inv_left] using this)
  constructor
  · intro H
    have par : ∀ x : Val, x ≠ 0 → cross (r.1 *ᵥ x) (r'.1 *ᵥ x) = 0 := fun x hx => by
      have e := H x (r'.1 *ᵥ x) hx (ne r' hx)
      have z : cross (r'.1 *ᵥ x) (r'.1 *ᵥ x) = 0 := by simp [cross]; ring
      rw [share, share, z, zero_pow two_ne_zero, zero_div, div_eq_zero_iff] at e
      exact pow_eq_zero_iff two_ne_zero |>.1 (e.resolve_right (mul_ne_zero (cross_opp h (ne r hx)) (cross_opp h (ne r' hx))))
    have a := par ![1, 0] fun e => by simpa using congrFun e 0
    have b := par ![0, 1] fun e => by simpa using congrFun e 1
    have c := par ![1, 1] fun e => by simpa using congrFun e 0
    have d : r.1.det ≠ 0 := (r.1.isUnit_iff_isUnit_det.1 r.isUnit).ne_zero
    rw [Matrix.det_fin_two] at d
    simp [cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b c
    refine ⟨(r'.1 0 0 * r.1 1 1 - r.1 0 1 * r'.1 1 0) / (r.1 0 0 * r.1 1 1 - r.1 0 1 * r.1 1 0), ?_⟩
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff d]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination r.1 0 1 * a
    · linear_combination r.1 0 1 * (c - a - b) - r.1 0 0 * b
    · linear_combination r.1 1 1 * a
    · linear_combination r.1 1 1 * (c - a - b) - r.1 1 0 * b
  · rintro ⟨l, e⟩ x y hx hy
    have l0 : l ≠ 0 := fun l0 => ne r' hx (by rw [e, l0, zero_smul, Matrix.zero_mulVec])
    have k : r'.1 *ᵥ x = l • (r.1 *ᵥ x) := by rw [e, Matrix.smul_mulVec]
    have c1 : ∀ u v : Val, cross (l • u) v = l * cross u v := fun u v => by simp [cross]; ring
    have c2 : ∀ u : Val, cross (l • u) (J *ᵥ (l • u)) = l ^ 2 * cross u (J *ᵥ u) := fun u => by rw [Matrix.mulVec_smul]; simp [cross]; ring
    rw [k, share, share, c1, c2, mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 l0)]

/-! ## A loop chooses the opposite, or forbids it -/

/-- A value fits a loop when going round brings it back. -/
def Fits (S : Table) (v : Val) : Prop := cross v (S *ᵥ v) = 0

/-- With no number that fits, the two routes add up to less than the size. -/
theorem disc_of_no_fit {S : Table} (h : ∀ v, v ≠ 0 → ¬ Fits S v) : S.trace ^ 2 < 4 * S.det := by
  by_contra hc
  push Not at hc
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hc
  by_cases c0 : S 1 0 = 0
  · exact h ![1, 0] (fun e => by simpa using congrFun e 0) (by simp [Fits, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c0])
  · have q := Real.sq_sqrt (show 0 ≤ (S 0 0 + S 1 1) ^ 2 - 4 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) by linarith)
    set d := √((S 0 0 + S 1 1) ^ 2 - 4 * (S 0 0 * S 1 1 - S 0 1 * S 1 0))
    refine h ![S 0 0 - S 1 1 + d, 2 * S 1 0] (fun e => c0 (by simpa using congrFun e 1)) ?_
    simp [Fits, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination S 1 0 * q

/-- What a step keeps, when no number fits it. -/
theorem chosen {S : Table} (h : S.trace ^ 2 < 4 * S.det) : ∃ J : Table, J * J = -1 ∧ S * J = J * S ∧
    ∀ K : Table, K * K = -1 → (S * K = K * S ∨ S * K = -(K * S)) → K = J ∨ K = -J := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  have p : 0 < 4 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) - (S 0 0 + S 1 1) ^ 2 := by linarith
  have q := Real.sq_sqrt p.le
  have d0 := (Real.sqrt_pos.2 p).ne'
  set d := √(4 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) - (S 0 0 + S 1 1) ^ 2)
  have c0 : S 1 0 ≠ 0 := fun c0 => by rw [c0] at p; nlinarith [sq_nonneg (S 0 0 - S 1 1)]
  refine ⟨!![(S 0 0 - S 1 1) / d, 2 * S 0 1 / d; 2 * S 1 0 / d, (S 1 1 - S 0 0) / d], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | ring1 | linear_combination q
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · intro K hK hc
    obtain ⟨k, t⟩ := opp_entries hK
    have k11 : K 1 1 = -K 0 0 := by linear_combination t
    have m0 : K 1 0 ≠ 0 := fun m0 => by rw [m0] at k; nlinarith [sq_nonneg (K 0 0)]
    rcases hc with hc | hc
    · have e0 := congrFun (congrFun hc 0) 0
      have e1 := congrFun (congrFun hc 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, k11] at e0 e1
      have a0 : K 0 0 = K 1 0 * d / (2 * S 1 0) * ((S 0 0 - S 1 1) / d) := by field_simp; linear_combination e1
      have a1 : K 0 1 = K 1 0 * d / (2 * S 1 0) * (2 * S 0 1 / d) := by field_simp; linear_combination -e0
      have a2 : K 1 0 = K 1 0 * d / (2 * S 1 0) * (2 * S 1 0 / d) := by field_simp
      set l := K 1 0 * d / (2 * S 1 0) with hl
      have l1 : l ^ 2 = 1 := by
        have z : (4 * S 1 0 ^ 2) * (K 0 0 * K 0 0 + K 0 1 * K 1 0) = K 1 0 ^ 2 * ((S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 * S 1 0) := by
          have x0 : 2 * S 1 0 * K 0 0 = K 1 0 * (S 0 0 - S 1 1) := by linear_combination e1
          have x1 : S 1 0 * K 0 1 = S 0 1 * K 1 0 := by linear_combination -e0
          linear_combination (2 * S 1 0 * K 0 0 + K 1 0 * (S 0 0 - S 1 1)) * x0 + 4 * S 1 0 * K 1 0 * x1
        rw [hl, div_pow, div_eq_one_iff_eq (by positivity)]
        rw [k] at z
        linear_combination K 1 0 ^ 2 * q + z
      rcases mul_self_eq_one_iff.1 ((pow_two l).symm.trans l1) with e | e
      all_goals rw [e] at a0 a1 a2
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp
        · linear_combination a0
        · linear_combination a1
        · linear_combination a2
        · rw [k11, a0]; ring
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp
        · linear_combination a0
        · linear_combination a1
        · linear_combination a2
        · rw [k11, a0]; ring
    · exfalso
      have e0 := congrFun (congrFun hc 0) 0
      have e1 := congrFun (congrFun hc 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, k11] at e0 e1
      have tr : S 1 1 = -S 0 0 := by
        have := (mul_eq_zero.1 (show K 1 0 * (S 0 0 + S 1 1) = 0 by linear_combination e1)).resolve_left m0
        linear_combination this
      rw [tr] at p
      have z : (S 0 1 * K 1 0 - K 0 1 * S 1 0) ^ 2 = 4 * S 0 0 ^ 2 * K 0 0 ^ 2 + 4 * (S 0 1 * S 1 0) * (1 + K 0 0 ^ 2) := by
        linear_combination (S 0 1 * K 1 0 + K 0 1 * S 1 0 - 2 * S 0 0 * K 0 0) * e0 - 4 * S 0 1 * S 1 0 * k
      nlinarith [sq_nonneg (S 0 1 * K 1 0 - K 0 1 * S 1 0), sq_nonneg (K 0 0), sq_nonneg (S 0 0), mul_pos p (show 0 < 1 + K 0 0 ^ 2 by positivity)]

/-- **A loop that no number fits keeps exactly one opposite.** -/
theorem loop_chooses {g : Step} (h : ∀ v, v ≠ 0 → ¬ Fits g.1 v) : ∃! o : Opp, g • o = o := by
  obtain ⟨J, hJ, c, u⟩ := chosen (disc_of_no_fit h)
  refine ⟨Opp.of J hJ, (keeps_iff g hJ).2 (.inl c), ?_⟩
  rintro ⟨s, K, hK, rfl⟩ hk
  exact (of_eq hK hJ).2 (u K hK ((keeps_iff g hK).1 hk))

/-- **A loop that some number fits keeps none**, unless it leaves every value alone or its two routes add to `0`. -/
theorem loop_forbids {g : Step} {v : Val} (hv : v ≠ 0) (h : Fits g.1 v) (t : g.1.trace ≠ 0) (n : ∀ l : ℝ, g.1 ≠ l • 1) (o : Opp) : g • o ≠ o := by
  obtain ⟨s, J, hJ, rfl⟩ := o
  intro k
  obtain ⟨a, b⟩ := opp_entries hJ
  rcases (keeps_iff g hJ).1 k with c | c
  · obtain ⟨l, hl⟩ : ∃ l : ℝ, g.1 *ᵥ v = l • v := by
      by_cases v0 : v 0 = 0
      · have v1 : v 1 ≠ 0 := fun v1 => hv (by ext i; fin_cases i <;> simp [v0, v1])
        refine ⟨(g.1 *ᵥ v) 1 / v 1, ?_⟩
        have : (g.1 *ᵥ v) 0 = 0 := (mul_eq_zero.1 (show v 1 * (g.1 *ᵥ v) 0 = 0 by rw [Fits, cross, v0] at h; linear_combination -h)).resolve_left v1
        ext i; fin_cases i
        · simp [this, v0]
        · simp [v1]
      · refine ⟨(g.1 *ᵥ v) 0 / v 0, ?_⟩
        rw [Fits, cross] at h
        ext i; fin_cases i
        · simp [v0]
        · change (g.1 *ᵥ v) 1 = (g.1 *ᵥ v) 0 / v 0 * v 1
          field_simp; linear_combination h
    have hw : g.1 *ᵥ (J *ᵥ v) = l • (J *ᵥ v) := by rw [Matrix.mulVec_mulVec, c, ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul]
    have d := cross_opp hJ hv
    set w := J *ᵥ v
    have p0 := congrFun hl 0
    have p1 := congrFun hl 1
    have q0 := congrFun hw 0
    have q1 := congrFun hw 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at p0 p1 q0 q1
    rw [cross] at d
    refine n l ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> apply mul_right_cancel₀ d
    · linear_combination w 1 * p0 - v 1 * q0
    · linear_combination v 0 * q0 - w 0 * p0
    · linear_combination w 1 * p1 - v 1 * q1
    · linear_combination v 0 * q1 - w 0 * p1
  · have m0 : J 1 0 ≠ 0 := fun m0 => by rw [m0] at a; nlinarith [sq_nonneg (J 0 0)]
    have e := congrFun (congrFun c 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    rw [Matrix.trace_fin_two] at t
    exact t ((mul_eq_zero.1 (show J 1 0 * (g.1 0 0 + g.1 1 1) = 0 by linear_combination e - g.1 1 0 * b)).resolve_left m0)

/-! ## The loop of one `+` and one `×` -/

/-- Once round `x + y = s`, `x × y = p`: from `x` to `p / x`, and on to `s − p / x`. -/
noncomputable def round (s p : ℝ) (hp : p ≠ 0) : Step := Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, -p; 1, 0] (by simpa [Matrix.det_fin_two] using hp)

theorem round_table (s p : ℝ) (hp : p ≠ 0) : (round s p hp).1 = !![s, -p; 1, 0] := rfl

/-- What fits this step is what fits the two constraints. -/
theorem round_fits (s p : ℝ) (hp : p ≠ 0) (x : ℝ) : Fits (round s p hp).1 ![x, 1] ↔ ∃ y, Reach.Loop s p x y := by
  rw [Reach.loop_iff, round_table]
  simp [Fits, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> intro h <;> linear_combination h

/-- **If no number fits the two constraints, they choose one opposite.** -/
theorem sum_product_chooses {s p : ℝ} (h : s ^ 2 < 4 * p) (hp : p ≠ 0) : ∃! o : Opp, round s p hp • o = o := by
  refine loop_chooses fun v hv f => hv ?_
  simp [round_table, Fits, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at f
  have k : (2 * v 0 - s * v 1) ^ 2 + (4 * p - s ^ 2) * v 1 ^ 2 = 0 := by linear_combination 4 * f
  have v1 : v 1 = 0 := by
    by_contra v1
    nlinarith [sq_nonneg (2 * v 0 - s * v 1), mul_pos (sub_pos.2 h) (pow_pos (abs_pos.2 v1) 2), sq_abs (v 1)]
  have v0 : v 0 = 0 := by
    rw [v1] at f; simpa using f
  ext i; fin_cases i <;> simp [v0, v1]

/-- The opposite of `Chains.lean`, `p/q ↦ −q/p`. -/
def usual : Table := !![0, -1; 1, 0]

theorem usual_sq : usual * usual = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [usual, Matrix.mul_apply, Fin.sum_univ_two]

theorem usual_opp (u : Val) : usual *ᵥ u = Chains.opp u := by ext i; fin_cases i <;> simp [usual, Chains.opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem usual_share (u v : Val) : share usual u v = Chains.share u v := by
  rw [share, usual_opp, usual_opp, Chains.share]; simp [cross, Chains.opp, pow_two]

/-- **`0` in the `+` and `1` in the `×`, the loop that gives `i`, is itself the usual opposite**, and it keeps no other. -/
theorem zero_one : (round 0 1 one_ne_zero).1 = usual ∧ ∀ o : Opp, round 0 1 one_ne_zero • o = o ↔ o = Opp.of usual usual_sq := by
  have e : (round 0 1 one_ne_zero).1 = usual := rfl
  have k : round 0 1 one_ne_zero • Opp.of usual usual_sq = Opp.of usual usual_sq := (keeps_iff _ _).2 (.inl (by rw [e]))
  exact ⟨e, fun o => ⟨fun h => (sum_product_chooses (by norm_num) one_ne_zero).unique h k, by rintro rfl; exact k⟩⟩

/-- **`5` and `6`, which `2` and `3` fit, keep no opposite.** -/
theorem five_six (o : Opp) : round 5 6 (by norm_num) • o ≠ o := by
  refine loop_forbids (v := ![2, 1]) (fun e => by simpa using congrFun e 1) ((round_fits 5 6 _ 2).2 ⟨3, (Reach.loop_plain ..).2 (by norm_num)⟩) ?_ ?_ o
  · simp [round_table, Matrix.trace_fin_two]
  · intro l e
    simpa [round_table] using congrFun (congrFun e 1) 0

/-! ## Three nodes and one open loop -/

/-- A probe `0` and two others, `1` and `2`. The links `1 → 2` and `1 → 0` change nothing, and `0 → 2` is one step `g`. So the loop does not close unless `g` is `1`. -/
def triangle (g : Step) : Net (Fin 3) (Fin 3) Step := ⟨![1, 1, 0], ![2, 0, 2], ![1, 1, g]⟩

theorem direct (g : Step) : Walk (triangle g) 1 2 1 := by simpa [triangle] using Walk.along (G := triangle g) 0 (.stay 1)

theorem around (g : Step) : Walk (triangle g) 1 2 g := by simpa [triangle] using Walk.along (G := triangle g) 2 (Walk.along (G := triangle g) 1 (.stay 1))

/-- The three nodes can have opposites exactly when `g` keeps one. -/
theorem triangle_iff (g : Step) : (∃ f : Fin 3 → Opp, Meets (triangle g) f) ↔ ∃ o : Opp, g • o = o := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 1, by rw [← hf.walk (around g), hf.walk (direct g), one_smul]⟩
  · rintro ⟨o, h⟩
    refine ⟨fun _ => o, fun l => ?_⟩
    fin_cases l
    · exact (one_smul _ o).symm
    · exact (one_smul _ o).symm
    · exact h.symm

/-- **An open loop that every probe can live with.** With the loop of `0` and `1`, every node has the usual opposite. Compared along the link between them, `1/0` at one node never goes with `1/0` at the
other. Compared through the probe it always does. Both are facts, and every probe finds both. -/
theorem open_but_agreed : Meets (triangle (round 0 1 one_ne_zero)) (fun _ => Opp.of usual usual_sq) ∧
    odds (Opp.of usual usual_sq) ((1 : Step).1 *ᵥ ![1, 0]) ![1, 0] = 0 ∧ odds (Opp.of usual usual_sq) ((round 0 1 one_ne_zero).1 *ᵥ ![1, 0]) ![1, 0] = 1 := by
  refine ⟨fun l => ?_, ?_, ?_⟩
  · fin_cases l
    · exact (one_smul _ _).symm
    · exact (one_smul _ _).symm
    · exact ((zero_one.2 _).2 rfl).symm
  · rw [odds_of, usual_share]; simp [Chains.share]
  · rw [odds_of, usual_share, zero_one.1, usual_opp]; simp [Chains.share, Chains.opp]

/-- **An open loop that no probes can live with.** -/
theorem open_and_refused : ¬ ∃ f : Fin 3 → Opp, Meets (triangle (round 5 6 (by norm_num))) f := by
  rw [triangle_iff]; exact fun ⟨o, h⟩ => five_six o h

end Distinctions.Probes
