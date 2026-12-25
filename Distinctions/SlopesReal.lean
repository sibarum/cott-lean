import Distinctions.Slopes
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.BigOperators.Field

/-!
# Slopes over the real numbers

`Slopes.lean` moves lines along series and never mentions a limit. Here the lines are real functions of `t`, with `x` at `t`.

* **There are functions that fit** near the place, wherever things move simply (`fitting_exists`), and each is there the sum of its series. For pairs and
  loops this is the implicit function theorem, which is known.
* **Their derivatives are what the series says**, of every order (`real_slopes`). That holds for any smooth functions that fit.

The proof uses that taking the series of a function respects `+` and `*` (`taylor`), so functions that fit give series that fit, and there is only one.
-/

namespace Distinctions.Ledger.Slopes

open PowerSeries TrivSqZeroExt Filter Topology
open scoped DualNumber ContDiff

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-! ## Functions near a place -/

/-- The functions that are smooth at `p`: near `p` each is the sum of its series. -/
def Good (p : E) : Subring (E → ℝ) where
  carrier := {f | ContDiffAt ℝ ω f p}
  mul_mem' {f g} (h : ContDiffAt ℝ ω f p) (h' : ContDiffAt ℝ ω g p) := h.mul h'
  one_mem' := (contDiffAt_const : ContDiffAt ℝ ω (fun _ => (1 : ℝ)) p)
  add_mem' {f g} (h : ContDiffAt ℝ ω f p) (h' : ContDiffAt ℝ ω g p) := h.add h'
  zero_mem' := (contDiffAt_const : ContDiffAt ℝ ω (fun _ => (0 : ℝ)) p)
  neg_mem' {f} (h : ContDiffAt ℝ ω f p) := h.neg

theorem good {p : E} (f : Good p) : ContDiffAt ℝ ω f.1 p := f.2

/-- Those that are `0` all round `p`. -/
def Gone (p : E) : Ideal (Good p) where
  carrier := {f | ∀ᶠ t in 𝓝 p, f.1 t = 0}
  add_mem' h h' := by filter_upwards [h, h'] with t a b; change _ + _ = (0 : ℝ); rw [a, b, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c f h := by filter_upwards [h] with t a; change _ * _ = (0 : ℝ); rw [a, mul_zero]

/-- Smooth functions, told apart only by what they do near `p`. -/
abbrev Near (p : E) := Good p ⧸ Gone p

variable {p : E}

/-- A function as what it does near `p`. -/
def near (f : E → ℝ) (h : ContDiffAt ℝ ω f p) : Near p := Ideal.Quotient.mk _ ⟨f, h⟩

theorem near_eq {f g : E → ℝ} {hf : ContDiffAt ℝ ω f p} {hg : ContDiffAt ℝ ω g p} : near f hf = near g hg ↔ ∀ᶠ t in 𝓝 p, f t = g t := by
  rw [near, near, Ideal.Quotient.eq]
  exact eventually_congr (.of_forall fun t => sub_eq_zero)

theorem near_surj (a : Near p) : ∃ f h, near f h = a := by
  obtain ⟨⟨f, h⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨f, h, rfl⟩

/-- The value at `p`. -/
def value (p : E) : Near p →+* ℝ :=
  Ideal.Quotient.lift _ ((Pi.evalRingHom (fun _ : E => ℝ) p).comp (Good p).subtype) fun f h => by
    have h : ∀ᶠ t in 𝓝 p, f.1 t = 0 := h
    exact h.self_of_nhds

theorem value_near (f : E → ℝ) (h : ContDiffAt ℝ ω f p) : value p (near f h) = f p := rfl

theorem down_near : Down (Near p) (value p) := ⟨fun a ha => by
  obtain ⟨f, h, rfl⟩ := near_surj a
  rw [value_near, isUnit_iff_ne_zero] at ha
  refine .of_mul_eq_one (near f⁻¹ (h.inv ha)) (near_eq (hf := h.mul (h.inv ha)) (hg := contDiffAt_const (c := 1)) |>.2 ?_)
  filter_upwards [h.continuousAt.eventually_ne ha] with t ht
  exact mul_inv_cancel₀ ht⟩

/-- A number as a function that stays still. -/
def stays (p : E) : ℝ →+* Near p where
  toFun c := near (fun _ => c) contDiffAt_const
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Going somewhere first. -/
def after (g : E → E') (hg : ContDiffAt ℝ ω g p) : Near (g p) →+* Near p :=
  Ideal.Quotient.lift _
    { toFun f := near (f.1 ∘ g) (ContDiffAt.comp p (good f) hg), map_one' := rfl, map_zero' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl }
    fun _ h => near_eq (hg := contDiffAt_const (c := 0)).2 (hg.continuousAt.eventually h)

/-- How a function of two numbers changes with the second, beside its value. -/
noncomputable def second (p : ℝ × ℝ) : Near p →+* ℝ[ε] :=
  Ideal.Quotient.lift _
    { toFun f := (f.1 p, fderiv ℝ f.1 p (0, 1))
      map_one' := by ext <;> simp [Pi.one_def]
      map_zero' := by ext <;> simp [Pi.zero_def]
      map_add' f g := by
        have hf := (good f).differentiableAt (by simp)
        have hg := (good g).differentiableAt (by simp)
        ext
        · rfl
        · change fderiv ℝ (f.1 + g.1) p (0, 1) = _
          rw [fderiv_add hf hg]; rfl
      map_mul' f g := by
        have hf := (good f).differentiableAt (by simp)
        have hg := (good g).differentiableAt (by simp)
        ext
        · rfl
        · change fderiv ℝ (f.1 * g.1) p (0, 1) = _
          rw [fderiv_mul hf hg]
          change f.1 p * fderiv ℝ g.1 p (0, 1) + g.1 p * fderiv ℝ f.1 p (0, 1) = f.1 p * fderiv ℝ g.1 p (0, 1) + fderiv ℝ f.1 p (0, 1) * g.1 p
          ring }
    fun f h => by
      have h' : f.1 =ᶠ[𝓝 p] fun _ => 0 := h
      ext
      · exact h'.self_of_nhds
      · change fderiv ℝ f.1 p (0, 1) = 0
        rw [h'.fderiv_eq]; simp

theorem second_near {p : ℝ × ℝ} (f : ℝ × ℝ → ℝ) (h : ContDiffAt ℝ ω f p) : second p (near f h) = (f p, fderiv ℝ f p (0, 1)) := rfl

/-- The series of a function: its derivatives, each over `1 * 2 * … * k`. -/
noncomputable def taylor (t : ℝ) : Near t →+* ℝ⟦X⟧ :=
  Ideal.Quotient.lift _
    { toFun f := PowerSeries.mk fun n => iteratedDeriv n f.1 t / n.factorial
      map_one' := by
        ext n
        rw [coeff_mk, show ((1 : Good t) : ℝ → ℝ) = fun _ => 1 from rfl, iteratedDeriv_const, coeff_one]
        by_cases h : n = 0 <;> simp [h]
      map_zero' := by
        ext n
        rw [coeff_mk, show ((0 : Good t) : ℝ → ℝ) = fun _ => 0 from rfl, iteratedDeriv_const]
        simp
      map_add' f g := by
        ext n
        simp only [coeff_mk, map_add]
        change iteratedDeriv n (f.1 + g.1) t / _ = _
        rw [iteratedDeriv_add ((good f).of_le le_top) ((good g).of_le le_top), add_div]
      map_mul' f g := by
        ext n
        simp only [coeff_mk, coeff_mul]
        change iteratedDeriv n (f.1 * g.1) t / _ = _
        rw [iteratedDeriv_mul ((good f).of_le le_top) ((good g).of_le le_top), Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Nat.cast_choose _ (by simpa [Nat.lt_succ_iff] using hi)]
        field_simp [Nat.factorial_ne_zero] }
    fun f h => by
      have h' : f.1 =ᶠ[𝓝 t] fun _ => 0 := h
      ext n
      simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mk, map_zero]
      rw [h'.iteratedDeriv_eq, iteratedDeriv_const]
      simp

theorem taylor_near {t : ℝ} (f : ℝ → ℝ) (h : ContDiffAt ℝ ω f t) (n : ℕ) : coeff n (taylor t (near f h)) = iteratedDeriv n f t / n.factorial :=
  by
  change coeff n (PowerSeries.mk fun n => iteratedDeriv n f t / (n.factorial : ℝ)) = _
  rw [coeff_mk]

theorem taylor_start (t : ℝ) (a : Near t) : constantCoeff (taylor t a) = value t a := by
  obtain ⟨f, h, rfl⟩ := near_surj a
  rw [← coeff_zero_eq_constantCoeff_apply, taylor_near, value_near]
  simp

/-- What does not follow itself step for step can be met by moving along with `t`. This is the implicit function theorem. -/
theorem meets {t₀ y₀ : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiffAt ℝ ω G (t₀, y₀)) (h₀ : G (t₀, y₀) = y₀) (h : fderiv ℝ G (t₀, y₀) (0, 1) ≠ 1) :
    ∃ φ : ℝ → ℝ, ContDiffAt ℝ ω φ t₀ ∧ φ t₀ = y₀ ∧ ∀ᶠ t in 𝓝 t₀, G (t, φ t) = φ t := by
  have hF : ContDiffAt ℝ ω (fun q : ℝ × ℝ => G q - q.2) (t₀, y₀) := hG.sub contDiffAt_snd
  have d : fderiv ℝ (fun q : ℝ × ℝ => G q - q.2) (t₀, y₀) = fderiv ℝ G (t₀, y₀) - .snd ℝ ℝ ℝ := by
    rw [fderiv_fun_sub (hG.differentiableAt (by simp)) differentiableAt_snd, fderiv_snd]
  have inv : (fderiv ℝ (fun q : ℝ × ℝ => G q - q.2) (t₀, y₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (sub_ne_zero.2 h)), ?_⟩
    ext
    simp [d]
  refine ⟨hF.implicitFunction (by simp) inv, hF.contDiffAt_implicitFunction (by simp) inv, hF.implicitFunction_apply_self (by simp) inv, ?_⟩
  filter_upwards [hF.eventually_apply_implicitFunction (by simp) inv] with t ht
  rw [h₀, sub_self, sub_eq_zero] at ht
  exact ht

/-! ## Moving -/

variable {e : Book ℕ} {v : ℕ → ℝ} {N S T : Set ℕ} {x : ℕ}

/-- As `Moved`, with smooth functions near `v x` in place of series. -/
structure Goes (e : Book ℕ) (v : ℕ → ℝ) (x : ℕ) (N T : Set ℕ) (w : ℕ → Near (v x)) : Prop where
  still : ∀ i ∈ N, w i = stays _ (v i)
  self : w x = near id contDiffAt_id
  starts : ∀ i ∈ T, value _ (w i) = v i
  fits : ∀ i ∈ T, i ≠ x → (e i).Holds w (w i)

theorem goes (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) (hx : x ∉ N) (hv : ∀ i ∈ T, i ≠ x → (e i).Holds v (v i)) :
    ∃ w, Goes e v x N T w := by
  induction h with
  | start =>
    classical
    let w : ℕ → Near (v x) := fun i => if i = x then near id contDiffAt_id else stays _ (v i)
    have wx : w x = near id contDiffAt_id := if_pos rfl
    have wN : ∀ i ∈ N, w i = stays _ (v i) := fun i hi => if_neg fun c : i = x => hx (c ▸ hi)
    refine ⟨w, wN, wx, ?_, fun i hi ne => ?_⟩
    · rintro i (rfl | hi)
      · rw [wx]; rfl
      · rw [wN i hi]; rfl
    · have iN := hi.resolve_left ne
      rw [wN i iN]
      exact (Entry.holds_congr (fun j hj => wN j (still i iN hj)) _).2 (Entry.holds_hom (stays (v x)) (hv i hi ne))
  | @line T i h new on f ih =>
    obtain ⟨w, m⟩ := ih fun j hj => hv j (.inr hj)
    have xT : x ∈ T := h.sub (.inl rfl)
    have NT : N ⊆ T := fun n hn => h.sub (.inr hn)
    have L : Lines e v N T (insert i T) := .line .none new on f
    obtain ⟨W, W1, W2, W3⟩ := lines_exist down_near L (fun j hj hS => hv j hj fun c => hS (c ▸ xT)) m.starts
      fun n hn => ⟨NT hn, fun k hk => by rw [m.still n hn, hk, map_intCast]⟩
    refine ⟨W, fun n hn => (W1 n (NT hn)).trans (m.still n hn), (W1 x xT).trans m.self, W2, fun j hj ne => ?_⟩
    by_cases jT : j ∈ T
    · rw [W1 j jT]
      exact (Entry.holds_congr (fun k hk => W1 k (h.closed still jT ne hk)) _).2 (m.fits j jT ne)
    · exact W3 j hj jT
  | @pair T a b s p h ha hb ab hs hp ea eb differ ih =>
    obtain ⟨w, m⟩ := ih fun j hj => hv j (.inr (.inr hj))
    have xT : x ∈ T := h.sub (.inl rfl)
    have NT : N ⊆ T := fun n hn => h.sub (.inr hn)
    have ax : a ≠ x := fun c => ha (c ▸ xT)
    have va := hv a (.inl rfl) ax
    rw [ea] at va
    obtain ⟨va1, va2⟩ := va
    obtain ⟨σ, hσ, σw⟩ := near_surj (w s)
    obtain ⟨π, hπ, πw⟩ := near_surj (w p)
    have σ0 : σ (v x) = v s := by rw [← m.starts s hs, ← σw]; rfl
    have π0 : π (v x) = v p := by rw [← m.starts p hp, ← πw]; rfl
    have cσ : ContDiffAt ℝ ω (fun q : ℝ × ℝ => σ q.1) (v x, v a) := ContDiffAt.comp (g := σ) (v x, v a) hσ contDiffAt_fst
    have cπ : ContDiffAt ℝ ω (fun q : ℝ × ℝ => π q.1) (v x, v a) := ContDiffAt.comp (g := π) (v x, v a) hπ contDiffAt_fst
    have cG : ContDiffAt ℝ ω (fun q : ℝ × ℝ => q.2 - (q.2 * q.2 - σ q.1 * q.2 + π q.1)) (v x, v a) := by fun_prop
    obtain ⟨φ, φs, φ0, hφ⟩ := meets cG (by simp only [σ0, π0]; linear_combination -v a * va1 + va2) (by
      have line : HasDerivAt (fun y : ℝ => ((v x, y) : ℝ × ℝ)) (0, 1) (v a) := HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
      have one := (cG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (v a) line
      have two : HasDerivAt (fun y : ℝ => y - (y * y - σ (v x) * y + π (v x))) (1 - (1 * v a + v a * 1 - σ (v x) * 1 + 0)) (v a) :=
        (hasDerivAt_id _).sub ((((hasDerivAt_id _).mul (hasDerivAt_id _)).sub ((hasDerivAt_id _).const_mul _)).add (hasDerivAt_const _ _))
      rw [one.unique two, σ0]
      intro c
      exact differ.ne_zero (by linear_combination -c - va1))
    let q : Near (v x) := near φ φs
    have q0 : value _ q = v a := φ0
    have hq : q * q - w s * q + w p = 0 := by
      rw [← σw, ← πw]
      refine (near_eq (hf := ((φs.mul φs).sub (hσ.mul φs)).add hπ) (hg := contDiffAt_const (c := 0))).2 ?_
      filter_upwards [hφ] with t ht
      simpa using ht
    let W : ℕ → Near (v x) := fun i => if i = a then q else if i = b then w s - q else w i
    have Wa : W a = q := if_pos rfl
    have Wb : W b = w s - q := by simp [W, ab.symm]
    have WT : ∀ i ∈ T, W i = w i := fun i hi => by
      simp [W, show i ≠ a from fun c => ha (c ▸ hi), show i ≠ b from fun c => hb (c ▸ hi)]
    refine ⟨W, fun n hn => (WT n (NT hn)).trans (m.still n hn), (WT x xT).trans m.self, ?_, ?_⟩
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
  | @loop S T y d z h hy ey round hd hz ap ih =>
    classical
    have ST : S ⊆ T := (Set.subset_insert _ _).trans round.sub
    have yT : y ∈ T := round.sub (.inl rfl)
    have xS : x ∈ S := h.sub (.inl rfl)
    have yx : y ≠ x := fun c => hy (c ▸ xS)
    have NS : N ⊆ S := fun n hn => h.sub (.inr hn)
    obtain ⟨w, m⟩ := ih fun j hj => hv j (ST hj)
    have hv' : ∀ i ∈ T, i ∉ insert y S → (e i).Holds v (v i) := fun i hi hS => hv i hi fun c => hS (.inr (c ▸ xS))
    have vyd : v y = v d := by have := hv y yT yx; rwa [ey] at this
    -- the loop with `y` put anywhere, as a function of two numbers
    let P : ℝ × ℝ := (v x, v y)
    let first : Near (v x) →+* Near P := after (p := P) Prod.fst contDiffAt_fst
    let w₀ : ℕ → Near P := fun i => if i = y then near Prod.snd contDiffAt_snd else first (w i)
    have w₀y : w₀ y = near Prod.snd contDiffAt_snd := if_pos rfl
    have w₀S : ∀ i ∈ S, w₀ i = first (w i) := fun i hi => if_neg fun c : i = y => hy (c ▸ hi)
    have value_first : ∀ a, value P (first a) = value _ a := fun a => by obtain ⟨f, hf, rfl⟩ := near_surj a; rfl
    obtain ⟨W, W1, W2, W3⟩ := lines_exist down_near round hv' (w₀ := w₀)
      (by rintro i (rfl | hi)
          · rw [w₀y]; rfl
          · rw [w₀S i hi, value_first, m.starts i hi])
      fun n hn => ⟨.inr (NS hn), fun k hk => by rw [w₀S n (NS hn), m.still n hn, hk, map_intCast, map_intCast]⟩
    obtain ⟨G, hG, GW⟩ := near_surj (W d)
    -- how it follows `y`
    have wz : ∀ i ∈ T, second P (W i) = z i := by
      refine lines_unique (w := fun i => second P (W i)) (down_dual (π := RingHom.id ℝ) ⟨fun _ h => h⟩) round ?_ (fun i hi => ?_)
        (fun i hi hS => Entry.holds_hom (second P) (W3 i hi hS)) hz.fits
      · rintro i (rfl | hi)
        · rw [W1 i (.inl rfl), w₀y, hz.self, second_near]
          ext
          · simp [P]
          · change fderiv ℝ Prod.snd P (0, 1) = _
            rw [fderiv_snd]; simp
        · rw [W1 i (.inr hi), w₀S i hi, hz.old i hi, ← m.starts i (hi)]
          obtain ⟨f, hf, fw⟩ := near_surj (w i)
          rw [← fw]
          change ((f (v x), fderiv ℝ (f ∘ Prod.fst) P (0, 1)) : ℝ × ℝ) = (f (v x), 0)
          have hf' : DifferentiableAt ℝ f P.1 := hf.differentiableAt (by simp)
          rw [fderiv_comp P hf' differentiableAt_fst, fderiv_fst]
          simp
      · rw [← W2 i hi]
        obtain ⟨f, hf, fw⟩ := near_surj (W i)
        rw [← fw]; rfl
    have zd : (z d).snd = fderiv ℝ G P (0, 1) := by rw [← wz d hd, ← GW]; rfl
    obtain ⟨φ, φs, φ0, hφ⟩ := meets (t₀ := v x) (y₀ := v y) hG
      (by have := W2 d hd; rw [← GW] at this; exact this.trans vyd.symm)
      (by rw [zd] at ap; intro c; exact ap.ne_zero (sub_eq_zero.2 c.symm))
    have cg : ContDiffAt ℝ ω (fun t => (t, φ t)) (v x) := contDiffAt_id.prodMk φs
    have gP : (fun t => (t, φ t)) (v x) = P := by simp [P, φ0]
    obtain ⟨along, al⟩ : ∃ r : Near P →+* Near (v x), ∀ f (hf : ContDiffAt ℝ ω f P),
        ∃ c, r (near f hf) = near (fun t => f (t, φ t)) c := by
      rw [← gP]; exact ⟨after _ cg, fun _ _ => ⟨_, rfl⟩⟩
    have aS : ∀ i ∈ S, along (W i) = w i := fun i hi => by
      rw [W1 i (.inr hi), w₀S i hi]
      obtain ⟨f, hf, fw⟩ := near_surj (w i)
      rw [← fw]
      obtain ⟨c, hc⟩ := al (f ∘ Prod.fst) (ContDiffAt.comp P (g := f) hf contDiffAt_fst)
      exact hc
    have ay : along (W y) = near φ φs := by
      rw [W1 y (.inl rfl), w₀y]
      obtain ⟨c, hc⟩ := al Prod.snd contDiffAt_snd
      exact hc
    have ad : along (W d) = near φ φs := by
      rw [← GW]
      obtain ⟨c, hc⟩ := al G hG
      rw [hc, near_eq]; exact hφ
    have av : ∀ a, value _ (along a) = value P a := fun a => by
      obtain ⟨f, hf, rfl⟩ := near_surj a
      obtain ⟨c, hc⟩ := al f hf
      rw [hc, value_near, value_near]; simp only [φ0, P]
    refine ⟨fun i => along (W i), fun n hn => (aS n (NS hn)).trans (m.still n hn), (aS x xS).trans m.self,
      fun i hi => (av _).trans (W2 i hi), fun i hi ne => ?_⟩
    by_cases iS : i ∈ insert y S
    · rcases iS with rfl | iS
      · rw [ey]; exact ay.trans ad.symm
      · simp only [aS i iS]
        exact (Entry.holds_congr (fun k hk => aS k (h.closed still iS ne hk)) _).2 (m.fits i iS ne)
    · exact Entry.holds_hom along (W3 i hi iS)

/-- **Moving as a series and moving as a function are the same.** -/
theorem goes_moved {w : ℕ → Near (v x)} (h : Goes e v x N T w) : Moved e v x N T (C (v x) + X) fun i => taylor _ (w i) where
  still i hi := by
    rw [h.still i hi]
    ext n
    change coeff n (taylor _ (near (fun _ => v i) contDiffAt_const)) = _
    rw [taylor_near, iteratedDeriv_const, coeff_C]
    by_cases hn : n = 0 <;> simp [hn]
  self := by
    simp only [h.self]
    ext n
    rw [taylor_near, iteratedDeriv_id, map_add, coeff_C, coeff_X]
    rcases n with _ | _ | n <;> simp
  starts i hi := by rw [taylor_start, h.starts i hi]
  fits i hi ne := Entry.holds_hom (taylor _) (h.fits i hi ne)

/-! ## In plain functions -/

/-- Real functions of `t`, one for each line, that go on fitting while `x` is `t`, near `t = v x`. -/
structure Fitting (e : Book ℕ) (v : ℕ → ℝ) (x : ℕ) (N T : Set ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ i ∈ T, ContDiffAt ℝ ω (f i) (v x)
  still : ∀ i ∈ N, ∀ᶠ t in 𝓝 (v x), f i t = v i
  self : ∀ᶠ t in 𝓝 (v x), f x t = t
  starts : ∀ i ∈ T, f i (v x) = v i
  fits : ∀ i ∈ T, i ≠ x → ∀ᶠ t in 𝓝 (v x), (e i).Holds (fun j => f j t) (f i t)

/-- What holds near `p` as a function holds at each place near `p`. -/
theorem holds_near {E₀ : Entry ℕ} {f : ℕ → E → ℝ} {g : E → ℝ} {W : ℕ → Near p} (hW : ∀ j ∈ E₀.mentions, ∃ c, W j = near (f j) c)
    (hg : ContDiffAt ℝ ω g p) (h : E₀.Holds W (near g hg)) : ∀ᶠ t in 𝓝 p, E₀.Holds (fun j => f j t) (g t) := by
  rcases E₀ with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, q, o⟩ | d <;> simp only [Entry.Holds] at h ⊢
  · simp
  · exact (near_eq (hg := contDiffAt_const (c := (n : ℝ)))).1 (h.trans (map_intCast (stays p) n).symm)
  · obtain ⟨a, ha⟩ := hW l (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW r (by simp [Entry.mentions])
    rw [ha, hb] at h; exact (near_eq (hg := a.add b)).1 h
  · obtain ⟨a, ha⟩ := hW l (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW r (by simp [Entry.mentions])
    rw [ha, hb] at h; exact (near_eq (hg := a.mul b)).1 h
  · obtain ⟨a, ha⟩ := hW t (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW s (by simp [Entry.mentions])
    rw [ha, hb] at h; exact (near_eq (hf := hg.add b)).1 h
  · obtain ⟨a, ha⟩ := hW t (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW s (by simp [Entry.mentions])
    rw [ha, hb] at h; exact (near_eq (hf := hg.mul b)).1 h
  · obtain ⟨a, ha⟩ := hW n (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW y (by simp [Entry.mentions])
    rw [ha, hb] at h; exact (near_eq (hg := a.mul b)).1 h
  · obtain ⟨a, ha⟩ := hW n (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW y (by simp [Entry.mentions])
    rw [ha, hb] at h
    obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · have h1 := (near_eq (hg := contDiffAt_const (c := (k : ℝ)))).1 (h1.trans (map_natCast (stays p) k).symm)
      have h2 := (near_eq (hg := b.pow k)).1 h2
      filter_upwards [h1, h2] with t h1 h2
      exact ⟨k, .inl ⟨h1, h2⟩⟩
    · have h1 := (near_eq (hg := contDiffAt_const (c := (-k : ℝ)))).1
        (h1.trans ((map_neg (stays p) _).trans (congrArg _ (map_natCast (stays p) k))).symm)
      have h2 := (near_eq (hf := hg.mul (b.pow k)) (hg := contDiffAt_const (c := 1))).1 h2
      filter_upwards [h1, h2] with t h1 h2
      exact ⟨k, .inr ⟨h1, h2⟩⟩
  · obtain ⟨a, ha⟩ := hW s (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW q (by simp [Entry.mentions])
    obtain ⟨c, hc⟩ := hW o (by simp [Entry.mentions])
    rw [ha, hb, hc] at h
    exact ((near_eq (hf := hg.add c)).1 h.1).and ((near_eq (hf := hg.mul c)).1 h.2)
  · obtain ⟨a, ha⟩ := hW d (by simp [Entry.mentions]); rw [ha] at h; exact near_eq.1 h

/-- **There are real functions that fit**, wherever things move simply. -/
theorem fitting_exists (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) (hx : x ∉ N)
    (hv : ∀ i ∈ T, i ≠ x → (e i).Holds v (v i)) : ∃ f, Fitting e v x N T f := by
  obtain ⟨w, m⟩ := goes h still hx hv
  choose f hf fw using fun i => near_surj (w i)
  refine ⟨f, fun i _ => hf i, fun i hi => near_eq.1 ((fw i).trans (m.still i hi)), near_eq.1 ((fw x).trans m.self),
    fun i hi => ?_, fun i hi ne => ?_⟩
  · rw [← m.starts i hi, ← fw i]; rfl
  · have := m.fits i hi ne
    rw [← fw i] at this
    exact holds_near (fun j _ => ⟨hf j, (fw j).symm⟩) (hf i) this

/-- And what holds at each place near `p` holds as a function, if a power has a number that stays still. -/
theorem near_holds {E₀ : Entry ℕ} {f : ℕ → E → ℝ} {g : E → ℝ} {W : ℕ → Near p} (hW : ∀ j ∈ E₀.mentions, ∃ c, W j = near (f j) c)
    (hg : ContDiffAt ℝ ω g p) (hp : ∀ n y, E₀ = .acted .polarize n y → ∀ᶠ t in 𝓝 p, f n t = f n p)
    (h : ∀ᶠ t in 𝓝 p, E₀.Holds (fun j => f j t) (g t)) : E₀.Holds W (near g hg) := by
  have here := h.self_of_nhds
  rcases E₀ with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, q, o⟩ | d <;> simp only [Entry.Holds] at h here ⊢
  · exact (near_eq (hg := contDiffAt_const (c := (n : ℝ)))).2 h |>.trans (map_intCast (stays p) n)
  · obtain ⟨a, ha⟩ := hW l (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW r (by simp [Entry.mentions])
    rw [ha, hb]; exact (near_eq (hg := a.add b)).2 h
  · obtain ⟨a, ha⟩ := hW l (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW r (by simp [Entry.mentions])
    rw [ha, hb]; exact (near_eq (hg := a.mul b)).2 h
  · obtain ⟨a, ha⟩ := hW t (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW s (by simp [Entry.mentions])
    rw [ha, hb]; exact (near_eq (hf := hg.add b)).2 h
  · obtain ⟨a, ha⟩ := hW t (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW s (by simp [Entry.mentions])
    rw [ha, hb]; exact (near_eq (hf := hg.mul b)).2 h
  · obtain ⟨a, ha⟩ := hW n (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW y (by simp [Entry.mentions])
    rw [ha, hb]; exact (near_eq (hg := a.mul b)).2 h
  · obtain ⟨a, ha⟩ := hW n (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW y (by simp [Entry.mentions])
    have c := hp n y rfl
    rw [ha, hb]
    have zero : ∀ k m : ℕ, (k : ℝ) = -m → k = 0 ∧ m = 0 := fun k m h => by
      have : ((k + m : ℕ) : ℝ) = 0 := by push_cast; rw [h]; ring
      have := Nat.cast_eq_zero.1 this
      omega
    obtain ⟨k, ⟨k1, -⟩ | ⟨k1, -⟩⟩ := here
    · refine ⟨k, .inl ⟨((near_eq (hg := contDiffAt_const (c := (k : ℝ)))).2 (c.mono fun t ht => ht.trans k1)).trans (map_natCast (stays p) k),
        (near_eq (hg := b.pow k)).2 ?_⟩⟩
      filter_upwards [h, c] with t ht ct
      rw [ct, k1] at ht
      obtain ⟨m, ⟨m1, m2⟩ | ⟨m1, m2⟩⟩ := ht
      · rw [m2, Nat.cast_injective m1]
      · obtain ⟨rfl, rfl⟩ := zero k m m1
        simpa using m2
    · refine ⟨k, .inr ⟨((near_eq (hg := contDiffAt_const (c := (-k : ℝ)))).2 (c.mono fun t ht => ht.trans k1)).trans
        ((map_neg (stays p) _).trans (congrArg _ (map_natCast (stays p) k))),
        (near_eq (hf := hg.mul (b.pow k)) (hg := contDiffAt_const (c := 1))).2 ?_⟩⟩
      filter_upwards [h, c] with t ht ct
      rw [ct, k1] at ht
      obtain ⟨m, ⟨m1, m2⟩ | ⟨m1, m2⟩⟩ := ht
      · obtain ⟨rfl, rfl⟩ := zero m k m1.symm
        simpa using m2
      · rw [Nat.cast_injective (neg_injective m1)]; exact m2
  · obtain ⟨a, ha⟩ := hW s (by simp [Entry.mentions]); obtain ⟨b, hb⟩ := hW q (by simp [Entry.mentions])
    obtain ⟨c, hc⟩ := hW o (by simp [Entry.mentions])
    rw [ha, hb, hc]
    exact ⟨(near_eq (hf := hg.add c)).2 (h.mono fun _ h => h.1), (near_eq (hf := hg.mul c)).2 (h.mono fun _ h => h.2)⟩
  · obtain ⟨a, ha⟩ := hW d (by simp [Entry.mentions]); rw [ha]; exact near_eq.2 h

/-- **They are the ordinary slopes.** Take any smooth real functions that go on fitting while `x` moves. Their value, slope, slope of the slope and so on
at `v x` are the parts of the one series that fits, times `1`, `1`, `1 * 2`, `1 * 2 * 3` and so on. -/
theorem real_slopes (h : Simple e v x N T) (still : ∀ i ∈ N, (e i).mentions ⊆ N) (hx : x ∉ N) (hv : ∀ i ∈ T, i ≠ x → (e i).Holds v (v i))
    {f : ℕ → ℝ → ℝ} (hf : Fitting e v x N T f) {w : ℕ → ℝ⟦X⟧} (hw : Moved e v x N T (C (v x) + X) w) :
    ∀ i ∈ T, ∀ k, iteratedDeriv k (f i) (v x) = k.factorial * coeff k (w i) := by
  classical
  let W : ℕ → Near (v x) := fun i => if hi : i ∈ T then near (f i) (hf.smooth i hi) else 0
  have WT : ∀ i (hi : i ∈ T), W i = near (f i) (hf.smooth i hi) := fun i hi => dif_pos hi
  have xT : x ∈ T := h.sub (.inl rfl)
  have g : Goes e v x N T W := by
    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, fun i hi ne => ?_⟩
    · rw [WT i (h.sub (.inr hi))]; exact near_eq.2 (hf.still i hi)
    · rw [WT x xT]; exact near_eq.2 hf.self
    · rw [WT i hi, value_near, hf.starts i hi]
    · rw [WT i hi]
      refine near_holds (fun j hj => ⟨_, WT j (h.closed still hi ne hj)⟩) _ (fun n y hE => ?_) (hf.fits i hi ne)
      have nN := h.powers still hi ne hE
      rw [hf.starts n (h.sub (.inr nN))]
      exact hf.still n nN
  obtain ⟨u, -, only⟩ := moves h still hx hv (g := C (v x) + X) (by simp)
  intro i hi k
  have := (only _ (goes_moved g) i hi).trans (only w hw i hi).symm
  rw [← this, WT i hi, taylor_near]
  field_simp

end Distinctions.Ledger.Slopes
