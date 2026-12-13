import AlgebraicPhysics.MotionClass

/-!
# The tessarine as a 2-spinor

Stage 1 of the hypothesis document's "Space: the tessarine as a spinor (3+1)". The `j`-split writes a
tessarine `x = u + v·j` as the pair of Gaussian integers `(x₊, x₋) = (u + v, u − v)` (`plus`, `minus`),
the `e₊/e₋` components. Multiplication is componentwise (`plus_mul`, `minus_mul`), and the split loses
nothing (`split_inj`). So a tessarine is a 2-spinor, and its direction is the point `x₊ : x₋` of the
projective line, the Riemann sphere.

## Elements, not flows

The document states its claims for flows `e^(θX)`. Those are not exact over the integers, so this file
works with single elements, as the engine does: multiplying by `x` sends a spinor `(z₊, z₋)` to
`(x₊z₊, x₋z₋)` (`act`), so it multiplies the direction by `ρ = x₊ / x₋`, kept as the pair `(x₊, x₋)`.

**The class on points is the class of `ρ`** (`classify_mat`). With `nP = |x₊|²`, `nQ = |x₋|²` and
`x₊·conj(x₋) = w + v·i`, `dirClass` reads

| class        | condition                                   | `ρ`                         |
| ------------ | ------------------------------------------- | --------------------------- |
| identity     | `nP = nQ`, `v = 0`, `w > 0`                 | `1`                         |
| elliptic     | `nP = nQ`, otherwise                        | on the unit circle, not `1` |
| hyperbolic   | `nP ≠ nQ`, `v = 0`, `w > 0`                 | positive real, not `1`      |
| loxodromic   | `nP ≠ nQ`, otherwise                        | the rest                    |

and `classify_mat` proves it is exactly `classify` of `t = trace²/det` for `mat x`, with the identity
read as parabolic (`t = 4`) and the degenerate cases as `hole` and `nullCone`. Both are functions of
integers, so this is a theorem for every tessarine, not a check on examples.

## What the units do on directions

* `i`, and every Gaussian scalar, is the identity on directions (`dirClass_scalar`): the overall phase.
* `j` and `k` are each a **half-turn** about the axis through `0` and `∞` (`j_k_halfTurn`): both send
  `ρ` to `−1`. A flow `e^(θk)` passes through `k` at `θ = π/2`, a rotation by `2θ = π`.
* `a + c·k` with `c ≠ 0` is a rotation (`kType_elliptic`). Its multiplier is `(a + ci)/(a − ci)`, and
  `x₊ · x₋ = a² + c²` is a positive real (`kType_norm`), so the multiplier is `(a + ci)²` up to a
  positive scale: the direction turns by twice the angle of `a + ci`, the spinor half-angle.
* `a + c·j` with `0 < |c| < |a|` is a boost (`jType_boost`), its multiplier `(a + c)/(a − c)` a
  positive real. This is the region a flow `e^(θj)` stays in, `cosh θ > |sinh θ|`. With
  `0 < |a| < |c|` the multiplier is negative: a boost composed with the half-turn `j`, which `classify`
  calls loxodromic (`jType_loxodromic`).
* A rotation times a boost about the same axis is loxodromic (`rotation_boost_loxodromic`), for
  example `(1 + k)(2 + j) = 2 + i + j + 2k`.
-/

open Matrix

namespace AlgebraicPhysics.Spinor

open Motion

/-! ## The split -/

/-- The `e₊` component `x₊ = u + v`. -/
def plus (x : Tess) : GaussianInt := x.u + x.v

/-- The `e₋` component `x₋ = u − v`. -/
def minus (x : Tess) : GaussianInt := x.u - x.v

theorem plus_mul (x y : Tess) : plus (Tess.mul x y) = plus x * plus y := by
  simp only [plus, Tess.mul]; ring

theorem minus_mul (x y : Tess) : minus (Tess.mul x y) = minus x * minus y := by
  simp only [minus, Tess.mul]; ring

/-- The split loses nothing: a tessarine is determined by its two components. -/
theorem split_inj {x y : Tess} (hp : plus x = plus y) (hm : minus x = minus y) : x = y := by
  have h2 : (2 : GaussianInt) ≠ 0 := by decide
  have hu : 2 * x.u = 2 * y.u := by
    have ex : 2 * x.u = plus x + minus x := by simp only [plus, minus]; ring
    have ey : 2 * y.u = plus y + minus y := by simp only [plus, minus]; ring
    rw [ex, ey, hp, hm]
  have hv : 2 * x.v = 2 * y.v := by
    have ex : 2 * x.v = plus x - minus x := by simp only [plus, minus]; ring
    have ey : 2 * y.v = plus y - minus y := by simp only [plus, minus]; ring
    rw [ex, ey, hp, hm]
  exact Tess.ext (mul_left_cancel₀ h2 hu) (mul_left_cancel₀ h2 hv)

/-- The units as spinors: `1 = (1, 1)`, `i = (i, i)`, `j = (1, −1)`, `k = (i, −i)`. -/
theorem split_units :
    (plus Tess.one, minus Tess.one) = (1, 1) ∧ (plus Tess.i, minus Tess.i) = (gi, gi) ∧
      (plus Tess.j, minus Tess.j) = (1, -1) ∧ (plus Tess.k, minus Tess.k) = (gi, -gi) := by
  decide

/-! ## The action on spinors and directions -/

/-- A tessarine's own spinor. -/
def spinor (x : Tess) : GaussianInt × GaussianInt := (plus x, minus x)

/-- Multiplying by `x`: componentwise on a spinor. -/
def act (x : Tess) (ψ : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  (plus x * ψ.1, minus x * ψ.2)

theorem act_spinor (x y : Tess) : act x (spinor y) = spinor (Tess.mul x y) := by
  simp [act, spinor, plus_mul, minus_mul]

theorem act_mul (x y : Tess) (ψ : GaussianInt × GaussianInt) :
    act (Tess.mul x y) ψ = act x (act y ψ) := by
  simp [act, plus_mul, minus_mul, mul_assoc]

/-- Two spinors with the same direction: `ψ₊ : ψ₋ = φ₊ : φ₋`. -/
def samePoint (ψ φ : GaussianInt × GaussianInt) : Prop := ψ.1 * φ.2 = ψ.2 * φ.1

/-- A Gaussian scalar, `i` among them, moves no direction. -/
theorem scalar_samePoint (g : GaussianInt) (ψ : GaussianInt × GaussianInt) :
    samePoint (act ⟨g, 0⟩ ψ) ψ := by
  simp only [samePoint, act, plus, minus, add_zero, sub_zero]; ring

/-- `j` sends `z₊ : z₋` to `z₊ : −z₋`, the half-turn `z ↦ −z`, and `k` does the same. -/
theorem j_k_halfTurn (ψ : GaussianInt × GaussianInt) :
    act Tess.j ψ = (ψ.1, -ψ.2) ∧ samePoint (act Tess.k ψ) (ψ.1, -ψ.2) := by
  refine ⟨?_, ?_⟩
  · simp [act, plus, minus, Tess.j]
  · simp only [samePoint, act, plus, minus, Tess.k, zero_add, zero_sub]; ring

/-! ## The class of the multiplier -/

/-- The class of a direction map `z ↦ ρz`. -/
inductive DirClass
  | zero | null | identity | elliptic | hyperbolic | loxodromic
  deriving DecidableEq, Repr

/-- How `t = trace²/det` reads each class: the identity is parabolic, `t = 4`. -/
def DirClass.toPoint : DirClass → PointClass
  | .zero => .hole
  | .null => .nullCone
  | .identity => .parabolic
  | .elliptic => .elliptic
  | .hyperbolic => .hyperbolic
  | .loxodromic => .loxodromic

theorem DirClass.toPoint_injective : Function.Injective DirClass.toPoint := by
  intro a b h; cases a <;> cases b <;> simp_all [DirClass.toPoint]

/-- The class of `ρ = P/Q` from `nP = |P|²`, `nQ = |Q|²` and `P·conj Q = w + v·i`. -/
def dirCore (nP nQ w v : ℤ) : DirClass :=
  if nP = 0 ∧ nQ = 0 then .zero
  else if nP = 0 ∨ nQ = 0 then .null
  else if nP = nQ then (if v = 0 ∧ 0 < w then .identity else .elliptic)
  else if v = 0 ∧ 0 < w then .hyperbolic else .loxodromic

/-- The class of a tessarine on directions. -/
def dirClass (x : Tess) : DirClass :=
  dirCore (nrm (plus x)) (nrm (minus x)) (wre (plus x) (minus x)) (wim (plus x) (minus x))

/-! ## It is the class of `t` -/

theorem nrm_nonneg (z : GaussianInt) : 0 ≤ nrm z := by unfold nrm; positivity

theorem nrm_eq_zero {z : GaussianInt} : nrm z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  by_contra hz; exact (nrm_pos hz).ne' h

theorem nrm_mul (P Q : GaussianInt) : nrm (P * Q) = nrm P * nrm Q := by simp [nrm]; ring

/-- `|P·conj Q|² = |P|²·|Q|²`. -/
theorem wre_wim_sq (P Q : GaussianInt) : wre P Q ^ 2 + wim P Q ^ 2 = nrm P * nrm Q := by
  simp [wre, wim, nrm]; ring

theorem wre_tr (P Q : GaussianInt) :
    wre ((P + Q) ^ 2) (P * Q) = (nrm P + nrm Q) * wre P Q + 2 * (nrm P * nrm Q) := by
  simp [wre, nrm, sq]; ring

theorem wim_tr (P Q : GaussianInt) : wim ((P + Q) ^ 2) (P * Q) = (nrm P - nrm Q) * wim P Q := by
  simp [wim, nrm, sq]; ring

/-- The strict AM–GM step: if `w² = nP·nQ` with `nP ≠ nQ`, then `2·nP·nQ < (nP + nQ)·|w|`. -/
theorem amgm {nP nQ w : ℤ} (hP : 0 < nP) (hQ : 0 < nQ) (hne : nP ≠ nQ) (hw : 0 < w)
    (hα : w ^ 2 = nP * nQ) : 2 * (nP * nQ) < (nP + nQ) * w := by
  have hd : 0 < (nP - nQ) ^ 2 := by have : nP - nQ ≠ 0 := sub_ne_zero.mpr hne; positivity
  have hX : 0 < (nP + nQ) * w := by positivity
  have hY : 0 < 2 * (nP * nQ) := by positivity
  have hsq : (2 * (nP * nQ)) ^ 2 < ((nP + nQ) * w) ^ 2 := by
    have : ((nP + nQ) * w) ^ 2 - (2 * (nP * nQ)) ^ 2 = nP * nQ * (nP - nQ) ^ 2 := by
      rw [mul_pow, hα]; ring
    nlinarith [mul_pos (mul_pos hP hQ) hd]
  nlinarith

theorem core (nP nQ w v A : ℤ) (hP : 0 ≤ nP) (hQ : 0 ≤ nQ) (hα : w ^ 2 + v ^ 2 = nP * nQ)
    (hA : nP * nQ = 0 → (A = 0 ↔ nP = 0 ∧ nQ = 0)) :
    classifyCore A (nP * nQ) ((nP + nQ) * w + 2 * (nP * nQ)) ((nP - nQ) * v) =
      (dirCore nP nQ w v).toPoint := by
  by_cases h0 : nP * nQ = 0
  · have hA' := hA h0
    have hor : nP = 0 ∨ nQ = 0 := mul_eq_zero.mp h0
    unfold classifyCore dirCore
    rw [if_pos h0]
    by_cases hb : nP = 0 ∧ nQ = 0
    · rw [if_pos (hA'.mpr hb), if_pos hb]; rfl
    · rw [if_neg (fun h => hb (hA'.mp h)), if_neg hb, if_pos hor]; rfl
  · have hP' : 0 < nP := lt_of_le_of_ne hP (fun h => h0 (by rw [← h]; ring))
    have hQ' : 0 < nQ := lt_of_le_of_ne hQ (fun h => h0 (by rw [← h]; ring))
    have hd1 : ¬(nP = 0 ∧ nQ = 0) := by omega
    have hd2 : ¬(nP = 0 ∨ nQ = 0) := by omega
    have hcl : ∀ W V : ℤ, classifyCore A (nP * nQ) W V =
        if V ≠ 0 ∨ W < 0 then .loxodromic else if W < 4 * (nP * nQ) then .elliptic
        else if W = 4 * (nP * nQ) then .parabolic else .hyperbolic := fun W V => by
      rw [classifyCore, if_neg h0]
    rw [hcl]
    by_cases he : nP = nQ
    · subst he
      have hlo : -nP ≤ w := by nlinarith [sq_nonneg v]
      have hhi : w ≤ nP := by nlinarith [sq_nonneg v]
      by_cases hc : v = 0 ∧ 0 < w
      · have hd : dirCore nP nP w v = .identity := by
          rw [dirCore, if_neg hd1, if_neg hd2, if_pos rfl, if_pos hc]
        obtain ⟨hv, hwp⟩ := hc
        subst hv
        have hw : w = nP := by nlinarith
        subst hw
        rw [hd, if_neg (by push Not; constructor <;> nlinarith), if_neg (by nlinarith),
          if_pos (by ring)]
        rfl
      · have hd : dirCore nP nP w v = .elliptic := by
          rw [dirCore, if_neg hd1, if_neg hd2, if_pos rfl, if_neg hc]
        have hlt : w < nP := by
          rcases not_and_or.mp hc with hv | hw
          · have : 0 < v ^ 2 := by positivity
            nlinarith
          · push Not at hw; omega
        rw [hd, if_neg (by push Not; constructor <;> nlinarith), if_pos (by nlinarith)]
        rfl
    · by_cases hc : v = 0 ∧ 0 < w
      · have hd : dirCore nP nQ w v = .hyperbolic := by
          rw [dirCore, if_neg hd1, if_neg hd2, if_neg he, if_pos hc]
        obtain ⟨hv, hw⟩ := hc
        subst hv
        have hα' : w ^ 2 = nP * nQ := by linarith
        have := amgm hP' hQ' he hw hα'
        rw [hd, if_neg (by push Not; constructor <;> nlinarith), if_neg (by nlinarith),
          if_neg (by nlinarith)]
        rfl
      · have hd : dirCore nP nQ w v = .loxodromic := by
          rw [dirCore, if_neg hd1, if_neg hd2, if_neg he, if_neg hc]
        rw [hd]
        by_cases hv : v = 0
        · subst hv
          have hw : w ≤ 0 := by
            rcases not_and_or.mp hc with h | h
            · exact absurd rfl h
            · push Not at h; exact h
          have hα' : (-w) ^ 2 = nP * nQ := by linarith
          have hw' : 0 < -w := by
            rcases lt_or_eq_of_le hw with h | h
            · linarith
            · subst h; nlinarith [mul_pos hP' hQ']
          have := amgm hP' hQ' he hw' hα'
          rw [if_pos (Or.inr (by nlinarith))]
          rfl
        · rw [if_pos (Or.inl (mul_ne_zero (sub_ne_zero.mpr he) hv))]
          rfl

/-- **The class on points of a tessarine is the class of its multiplier `ρ = x₊/x₋`**, for every
tessarine. -/
theorem classify_mat (x : Tess) :
    classify (Motion.inv (Tess.mat x)).1 (Motion.inv (Tess.mat x)).2 = (dirClass x).toPoint := by
  have h1 : (Motion.inv (Tess.mat x)).1 = (plus x + minus x) ^ 2 := by
    rw [Tess.inv_mat]; simp only [plus, minus]; ring
  have h2 : (Motion.inv (Tess.mat x)).2 = plus x * minus x := by
    rw [Tess.inv_mat]; simp only [plus, minus]; ring
  rw [h1, h2, classify, nrm_mul, wre_tr, wim_tr, dirClass]
  refine core _ _ _ _ _ (nrm_nonneg _) (nrm_nonneg _) (wre_wim_sq _ _) fun h0 => ?_
  rw [nrm_eq_zero, nrm_eq_zero, nrm_eq_zero, pow_eq_zero_iff two_ne_zero]
  rcases mul_eq_zero.mp h0 with h | h <;> rw [nrm_eq_zero] at h <;> simp [h]

/-- So a Gaussian scalar factor, the `i` part among them, does not change the class. -/
theorem dirClass_scalar {g : GaussianInt} (hg : g ≠ 0) (x : Tess) :
    dirClass (Tess.mul ⟨g, 0⟩ x) = dirClass x := by
  apply DirClass.toPoint_injective
  rw [← classify_mat, ← classify_mat, Tess.mat_mul]
  have hs : Tess.mat ⟨g, 0⟩ = g • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [Tess.mat]
  rw [hs, smul_mul_assoc, one_mul]
  exact classify_inv_smul hg _

theorem units_dirClass :
    dirClass Tess.one = .identity ∧ dirClass Tess.i = .identity ∧
      dirClass Tess.j = .elliptic ∧ dirClass Tess.k = .elliptic := by
  decide

/-! ## Rotations, boosts and spirals about the axis -/

/-- `a + c·k`. -/
def kType (a c : ℤ) : Tess := ⟨⟨a, 0⟩, ⟨0, c⟩⟩

/-- `a + c·j`. -/
def jType (a c : ℤ) : Tess := ⟨⟨a, 0⟩, ⟨c, 0⟩⟩

/-- `x₊ · x₋ = a² + c²`, a positive real: the multiplier of `a + c·k` is `(a + ci)²` up to scale. -/
theorem kType_norm (a c : ℤ) : plus (kType a c) * minus (kType a c) = ⟨a ^ 2 + c ^ 2, 0⟩ := by
  refine Zsqrtd.ext ?_ ?_ <;> simp [plus, minus, kType] <;> ring

/-- `x₊ · x₋ = a² − c²`, a real: the multiplier of `a + c·j` is `(a + c)²` up to a real scale. -/
theorem jType_norm (a c : ℤ) : plus (jType a c) * minus (jType a c) = ⟨a ^ 2 - c ^ 2, 0⟩ := by
  refine Zsqrtd.ext ?_ ?_ <;> simp [plus, minus, jType]
  ring

/-- **`a + c·k` with `c ≠ 0` is a rotation about the axis.** -/
theorem kType_elliptic {a c : ℤ} (hc : c ≠ 0) : dirClass (kType a c) = .elliptic := by
  have e1 : nrm (plus (kType a c)) = a ^ 2 + c ^ 2 := by simp [nrm, plus, kType]
  have e2 : nrm (minus (kType a c)) = a ^ 2 + c ^ 2 := by simp [nrm, minus, kType]
  have e3 : wre (plus (kType a c)) (minus (kType a c)) = a ^ 2 - c ^ 2 := by
    simp [wre, plus, minus, kType]; ring
  have e4 : wim (plus (kType a c)) (minus (kType a c)) = 2 * a * c := by
    simp [wim, plus, minus, kType]; ring
  have hN : 0 < a ^ 2 + c ^ 2 := by positivity
  rw [dirClass, e1, e2, e3, e4, dirCore, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg]
  rintro ⟨h1, h2⟩
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · omega
    · exact absurd h hc
  subst ha; nlinarith [sq_nonneg c]

theorem jType_values (a c : ℤ) :
    nrm (plus (jType a c)) = (a + c) ^ 2 ∧ nrm (minus (jType a c)) = (a - c) ^ 2 ∧
      wre (plus (jType a c)) (minus (jType a c)) = a ^ 2 - c ^ 2 ∧
      wim (plus (jType a c)) (minus (jType a c)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [nrm, wre, wim, plus, minus, jType]
  ring

/-- **`a + c·j` with `0 < |c| < |a|` is a boost along the axis.** -/
theorem jType_boost {a c : ℤ} (hc : c ≠ 0) (h : c ^ 2 < a ^ 2) : dirClass (jType a c) = .hyperbolic := by
  obtain ⟨e1, e2, e3, e4⟩ := jType_values a c
  have hp : (a + c) ^ 2 ≠ 0 := by
    intro hz; have : a + c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hz
    have : a = -c := by omega
    subst this; nlinarith
  have hq : (a - c) ^ 2 ≠ 0 := by
    intro hz; have : a - c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hz
    have : a = c := by omega
    subst this; nlinarith
  have hne : (a + c) ^ 2 ≠ (a - c) ^ 2 := by
    intro hz
    have : a * c = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · subst h'; nlinarith
    · exact hc h'
  rw [dirClass, e1, e2, e3, e4, dirCore, if_neg (fun h' => hp h'.1),
    if_neg (by rintro (h' | h'); exacts [hp h', hq h']), if_neg hne,
    if_pos ⟨rfl, by linarith⟩]

/-- `a + c·j` with `0 < |a| < |c|`: a boost composed with the half-turn `j`, loxodromic on points. -/
theorem jType_loxodromic {a c : ℤ} (ha : a ≠ 0) (h : a ^ 2 < c ^ 2) :
    dirClass (jType a c) = .loxodromic := by
  obtain ⟨e1, e2, e3, e4⟩ := jType_values a c
  have hc : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg a]
  have hp : (a + c) ^ 2 ≠ 0 := by
    intro hz; have : a + c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hz
    have : a = -c := by omega
    subst this; nlinarith
  have hq : (a - c) ^ 2 ≠ 0 := by
    intro hz; have : a - c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hz
    have : a = c := by omega
    subst this; nlinarith
  have hne : (a + c) ^ 2 ≠ (a - c) ^ 2 := by
    intro hz
    have : a * c = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact ha h'
    · exact hc h'
  rw [dirClass, e1, e2, e3, e4, dirCore, if_neg (fun h' => hp h'.1),
    if_neg (by rintro (h' | h'); exacts [hp h', hq h']), if_neg hne,
    if_neg (by rintro ⟨-, h'⟩; linarith)]

/-- **A rotation times a boost about the same axis is a spiral**: loxodromic on points. -/
theorem rotation_boost_loxodromic {a c a' c' : ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : c' ^ 2 < a' ^ 2) :
    dirClass (Tess.mul (kType a c) (jType a' c')) = .loxodromic := by
  set x := Tess.mul (kType a c) (jType a' c')
  have e1 : nrm (plus x) = (a ^ 2 + c ^ 2) * (a' + c') ^ 2 := by
    simp [x, plus_mul, nrm_mul]; simp [nrm, plus, kType, jType]
  have e2 : nrm (minus x) = (a ^ 2 + c ^ 2) * (a' - c') ^ 2 := by
    simp [x, minus_mul, nrm_mul]; simp [nrm, minus, kType, jType]
  have e3 : wre (plus x) (minus x) = (a ^ 2 - c ^ 2) * (a' ^ 2 - c' ^ 2) := by
    simp [x, plus_mul, minus_mul]; simp [wre, plus, minus, kType, jType]; ring
  have e4 : wim (plus x) (minus x) = 2 * a * c * (a' ^ 2 - c' ^ 2) := by
    simp [x, plus_mul, minus_mul]; simp [wim, plus, minus, kType, jType]; ring
  have hN : 0 < a ^ 2 + c ^ 2 := by positivity
  have hs : 0 < a' ^ 2 - c' ^ 2 := by linarith
  have ha' : a' ≠ 0 := by rintro rfl; nlinarith [sq_nonneg c']
  have hp : 0 < (a' + c') ^ 2 := by
    have : a' + c' ≠ 0 := by
      intro hz
      have : a' = -c' := by omega
      subst this; nlinarith
    positivity
  have hq : 0 < (a' - c') ^ 2 := by
    have : a' - c' ≠ 0 := by
      intro hz
      have : a' = c' := by omega
      subst this; nlinarith
    positivity
  have hpq : (a' + c') ^ 2 ≠ (a' - c') ^ 2 := by
    intro hz
    have : a' * c' = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact ha' h'
    · exact hc' h'
  have hne : (a ^ 2 + c ^ 2) * (a' + c') ^ 2 ≠ (a ^ 2 + c ^ 2) * (a' - c') ^ 2 := fun hz =>
    hpq (mul_left_cancel₀ hN.ne' hz)
  rw [dirClass, e1, e2, e3, e4, dirCore, if_neg (by
      rintro ⟨h1, -⟩; exact (mul_pos hN hp).ne' h1), if_neg (by
      rintro (h1 | h1)
      · exact (mul_pos hN hp).ne' h1
      · exact (mul_pos hN hq).ne' h1), if_neg hne, if_neg]
  rintro ⟨h1, h2⟩
  have ha : a = 0 := by
    have : 2 * a * c = 0 := by
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact h'
      · exact absurd h' hs.ne'
    rcases mul_eq_zero.mp this with h' | h'
    · omega
    · exact absurd h' hc
  subst ha
  nlinarith [mul_pos (by positivity : (0 : ℤ) < c ^ 2) hs]

/-- The example: the rotation `1 + k` times the boost `2 + j` is `2 + i + j + 2k`, a spiral. -/
theorem spiral_example :
    Tess.mul (kType 1 1) (jType 2 1) = ⟨2 + gi, 1 + 2 * gi⟩ ∧
      dirClass (Tess.mul (kType 1 1) (jType 2 1)) = .loxodromic := by
  decide

end AlgebraicPhysics.Spinor
