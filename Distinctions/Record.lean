import Distinctions.Histories

/-!
# Whether `+` and `×` can build the record

`LoopAsks.lean` leaves one thing over: a loop asks what a filter asks, and keeps no record. Here the filter, with its record, is built from the graph.

**With a record that was not used before, the filter is one `×`** (`filter_is_times`). The light is in the big port, and what comes out and the record are in the small ones. A filter in any other direction is the
same `×` with its ports renamed, and renaming is `+` and `×` too (`rename`, `filter_graph`). A filter can be put behind any graph without loops, and there is still no loop (`filter_behind`). So filters
in a row, each with a record of its own, need no step that is not a graph.

**That one `×` is enough for the squared rule** (`squared_rule_of_times`). Ask both small ports for the same number `k`. What is left at the far end is `k²`, `1/k²` or `−1`, and after a turn that keeps
opposites these are the three outcomes of `Chains.lean` (`asks_of_times`). So the filter steps, the tables they act on, and the number `s` of `TwoAnswers.lean` are not needed. What is assumed is in
`WrittenTimes`. It is weaker than `Written` (`times_of_written`).

**Plain `y + z = v` cannot be asked** in this way, if `×` can (`no_plus`). So that `×` can is still assumed. `Askable.lean` says which other graphs can.

**A record that is used twice is a loop, and there the graph does less than the filter.** The step on any light and any record is one graph without loops too (`step_graph`). But doing it twice joins two of them at
two ports. A filter then undoes itself. The graph, read as "some values fit", does not (`not_undone`). It does if a closed loop counts as nothing when it returns after two rounds but not one (`undone_by_rounds`),
which is the rule of `Joining.lean`.
-/

namespace Distinctions.Record

open Matrix Real Distinctions.Joining Distinctions.Chains Distinctions.TwoAnswers Distinctions.Undoing Distinctions.Histories
open Distinctions.Filter (step before dot)

/-! ## The filter is one `×` -/

theorem times_left (y z v : Fin 2 → ℝ) : left (.times : Tree ℝ Three) y z v ↔ y 0 * z 0 * v 1 - y 1 * z 1 * v 0 = 0 := by
  simp [left, Tree.fits, at_]

theorem plus_left (y z v : Fin 2 → ℝ) : left (.plus : Tree ℝ Three) y z v ↔ y 0 * z 1 * v 1 + y 1 * z 0 * v 1 - y 1 * z 1 * v 0 = 0 := by
  simp [left, Tree.fits, at_]

/-- **A filter that meets the light with an unused record is one `×`.** The record is in the first small port, and the light that comes out in the second. -/
theorem filter_is_times (y z v : Fin 2 → ℝ) : left (.times : Tree ℝ Three) y z v ↔ reads y z (step ![1, 0] (near v)) = 0 := by
  rw [times_left]
  simp [reads, near, before, step, Filter.along, dot, opp]
  constructor <;> intro h <;> linear_combination -h

/-! ## Renaming is a graph -/

theorem mulVec_ne {M : Matrix (Fin 2) (Fin 2) ℝ} (d : M.det ≠ 0) {u : Fin 2 → ℝ} (hu : u ≠ 0) : M *ᵥ u ≠ 0 :=
  fun e => hu (Matrix.eq_zero_of_mulVec_eq_zero d e)

/-- `+` and `×` can put the renaming `M` in front of any port. -/
def Renames (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (ι : Type) (T : Tree ℝ (Option ι)), ∃ T' : Tree ℝ (Option ι), ∀ u x, u ≠ 0 → (T'.fits (at_ u x) ↔ T.fits (at_ (M *ᵥ u) x))

theorem Renames.mul {M N : Matrix (Fin 2) (Fin 2) ℝ} (hM : Renames M) (hN : Renames N) (d : N.det ≠ 0) : Renames (M * N) := fun ι T => by
  obtain ⟨T₁, h₁⟩ := hM ι T
  obtain ⟨T₂, h₂⟩ := hN ι T₁
  exact ⟨T₂, fun u x hu => by rw [h₂ u x hu, h₁ _ x (mulVec_ne d hu), Matrix.mulVec_mulVec]⟩

theorem Renames.smul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Renames M) {l : ℝ} (hl : l ≠ 0) : Renames (l • M) := fun ι T => by
  obtain ⟨T', h⟩ := hM ι T
  exact ⟨T', fun u x hu => by rw [h u x hu, Matrix.smul_mulVec, tree_scale T hl]⟩

/-- `x ↦ a / x`: one `×`. -/
theorem renames_ratio {a : ℝ} (ha : a ≠ 0) : Renames !![0, a; 1, 0] := fun ι T => ⟨through (ratio a) T, fun u x hu => by
  rw [through_ratio ha T hu]
  have : !![0, a; 1, 0] *ᵥ u = ![a * u 1, u 0] := by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [this]⟩

/-- `x ↦ x + c`: one `+`. -/
theorem renames_shift (c : ℝ) : Renames !![1, c; 0, 1] := fun ι T => ⟨through (feed (crossed .plus) (num (-c))) T, fun u x hu => by
  have d : (!![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp [Matrix.det_fin_two]
  have key : ∀ y : Fin 2 → ℝ, (feed (crossed .plus) (num (-c))).fits (at_ y fun _ => u) ↔ Same y (!![1, c; 0, 1] *ᵥ u) := fun y => by
    rw [feed_settled (num_settles (-c)) _ (fun l y hl => tree_scale _ hl y _), crossed_fits]
    simp [Tree.fits, at_, Same, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor <;> intro h <;> linear_combination h
  rw [through_fits]
  constructor
  · rintro ⟨y, y0, hT, h⟩
    obtain ⟨l, hl, e⟩ := same_smul y0 (mulVec_ne d hu) ((key y).1 h)
    rw [e]; exact (tree_scale T hl y x).2 hT
  · exact fun h => ⟨_, mulVec_ne d hu, h, (key _).2 (by simp [Same]; ring)⟩⟩

/-- **Every renaming that can be undone is a graph of `+` and `×` without loops.** -/
theorem rename {M : Matrix (Fin 2) (Fin 2) ℝ} (d : M.det ≠ 0) : Renames M := by
  have low : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M.det ≠ 0 → M 1 0 ≠ 0 → Renames M := fun {M} d r => by
    have a : (-M.det / M 1 0 ^ 2) ≠ 0 := div_ne_zero (neg_ne_zero.2 d) (pow_ne_zero 2 r)
    have h := (((renames_shift (M 0 0 / M 1 0)).mul (renames_ratio a) (by simpa [Matrix.det_fin_two] using a)).mul (renames_shift (M 1 1 / M 1 0))
      (by simp [Matrix.det_fin_two])).smul r
    convert h using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two] <;> field_simp
    ring
  by_cases r : M 1 0 = 0
  · have p : M 0 0 ≠ 0 := fun e => d (by rw [Matrix.det_fin_two, e, r]; ring)
    have e : M = !![0, 1; 1, 0] * (!![0, 1; 1, 0] * M) := by
      rw [← Matrix.mul_assoc, show (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], Matrix.one_mul]
    have d' : (!![0, 1; 1, 0] * M).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (by simp [Matrix.det_fin_two]) d
    rw [e]
    exact (renames_ratio one_ne_zero).mul (low d' (by simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using p)) d'
  · exact low d r

/-- Rename all three ports of a graph. -/
theorem rename_three (G : Tree ℝ Three) {L M N : Matrix (Fin 2) (Fin 2) ℝ} (l : L.det ≠ 0) (m : M.det ≠ 0) (n : N.det ≠ 0) :
    ∃ G' : Tree ℝ Three, ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G' y z v ↔ left G (L *ᵥ y) (M *ᵥ z) (N *ᵥ v)) := by
  obtain ⟨G₁, h₁⟩ := rename l _ G
  obtain ⟨G₂, h₂⟩ := rename m _ (crossed G₁)
  obtain ⟨G₃, h₃⟩ := rename n _ (turned (crossed G₂))
  refine ⟨turned G₃, fun y z v hy hz hv => ?_⟩
  rw [left, turned_fits, h₃ _ _ hv, turned_fits, crossed_fits, h₂ _ _ hz, crossed_fits, h₁ _ _ hy, left]

/-- The names in which the filter at `u` is the one at `1/0`. -/
def names (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, u 1; -u 1, u 0]

theorem names_det {u : Fin 2 → ℝ} (h : Filter.sq u = 1) : (names u).det ≠ 0 := by
  have : (names u).det = Filter.sq u := by simp [names, Matrix.det_fin_two, Filter.sq]; ring
  rw [this, h]; exact one_ne_zero

/-- **The filter in any direction is a graph without loops**, one `×` with its ports renamed. -/
theorem filter_graph {u : Fin 2 → ℝ} (h : Filter.sq u = 1) :
    ∃ G : Tree ℝ Three, ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → (left G y z v ↔ reads y z (step u (near v)) = 0) := by
  obtain ⟨G, hG⟩ := rename_three .times (L := 1) (by simp) (names_det h) (names_det h)
  refine ⟨G, fun y z v hy hz hv => ?_⟩
  rw [hG y z v hy hz hv, times_left]
  simp [names, reads, near, before, step, Filter.along, dot, opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> intro e <;> linear_combination -e

/-! ## Filters in a row -/

/-- Two ports in front of the others. -/
def two (ι : Type) : ι ⊕ Option Unit ≃ Option (Option ι) :=
  ⟨fun o => o.elim (fun i => some (some i)) fun p => p.elim (some none) fun _ => none,
    fun o => o.elim (.inr (some ())) fun p => p.elim (.inr none) .inl,
    fun o => by rcases o with _ | _ | _ <;> rfl, fun o => by rcases o with _ | _ | _ <;> rfl⟩

/-- **A filter with an unused record can be put behind any graph without loops, and there is still no loop.** `light x` is the light that comes out of `T` when its other ports hold `x`. -/
theorem filter_behind {ι : Type} (T : Tree ℝ (Option ι)) (light : (ι → Fin 2 → ℝ) → Fin 2 → ℝ) (hT : ∀ z x, z ≠ 0 → (T.fits (at_ z x) ↔ dot z (light x) = 0))
    {u : Fin 2 → ℝ} (h : Filter.sq u = 1) :
    ∃ T' : Tree ℝ (Option (Option ι)), ∀ y z x, y ≠ 0 → z ≠ 0 → (T'.fits (at_ y (at_ z x)) ↔ reads y z (step u (before (light x))) = 0) := by
  obtain ⟨G, hG⟩ := filter_graph h
  refine ⟨.name (two ι) (.join T (turned G)), fun y z x hy hz => ?_⟩
  have l : (at_ y (at_ z x) ∘ two ι) ∘ Sum.inl = x := rfl
  have r : (at_ y (at_ z x) ∘ two ι) ∘ Sum.inr = at_ z fun _ => y := by funext o; rcases o with _ | _ <;> rfl
  simp only [Tree.fits, l, r]
  set a : Fin 2 → ℝ := ![reads y z (step u (before ![1, 0])), reads y z (step u (before ![0, 1]))] with ha
  have lin : ∀ w : Fin 2 → ℝ, reads y z (step u (before w)) = a 0 * w 0 + a 1 * w 1 := fun w => by
    simp [ha, reads, before, step, Filter.along, dot]; ring
  have p := fits_pair ![light x 0, light x 1] ![a 1, -a 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p
  rw [lin, show a 0 * light x 0 + a 1 * light x 1 = 0 ↔ light x 0 * -a 0 - light x 1 * a 1 = 0 by constructor <;> intro e <;> linear_combination -e, ← p]
  refine exists_congr fun w => and_congr_right fun w0 => and_congr ?_ ?_
  · rw [hT w x w0, dot]; constructor <;> intro e <;> linear_combination e
  · rw [turned_fits]
    change left G y z w ↔ _
    rw [hG y z w hy hz w0, near, lin]
    simp only [opp, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro e <;> linear_combination e

/-! ## The squared rule from one `×` -/

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ}

theorem opp_k (k : ℝ) : opp ![k, 1] = ![-1, k] := by ext i; fin_cases i <;> simp [opp]

/-- An eighth of a turn, up to size. -/
noncomputable def eighth : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; -(1 / 2), 1 / 2]

theorem eighth_keeps : Keeps eighth := (keeps_iff _).2 ⟨1 / 2, by norm_num, by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eighth, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩

theorem eighth_at (x : Fin 2 → ℝ) : eighth *ᵥ x = ![(x 0 + x 1) / 2, (x 1 - x 0) / 2] := by
  ext i; fin_cases i <;> simp [eighth, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- What is found at the near end, seen after the turn. -/
theorem seen (O : Odds D A) {K J} (Q : Asked D A .times K J) {t : Tree ℝ Unit} {c : ℝ} (ht : Settles t c) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0)
    (n : y 0 * z 0 ≠ 0) {l : ℝ} (l0 : l ≠ 0) (hl : ∀ a b : ℝ, y 0 * z 0 * b - y 1 * z 1 * a = l * (c * ((b - a) / 2) - (a + b) / 2)) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ v, v ≠ 0 → J y z v = p * D t.says (eighth *ᵥ v) := by
  have e : ∀ x, t.says (eighth *ᵥ x) ↔ left .times y z x := fun x => by
    rw [ht, times_left, hl, eighth_at]
    simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [mul_eq_zero, or_iff_right l0]
  have hu : ¬ left (.times : Tree ℝ Three) y z ![0, 1] := by rw [times_left]; simpa using n
  obtain ⟨p, p0, hp⟩ := Q.found y z hy hz ⟨_, ne_right one_ne_zero, hu⟩
  have L := left_says (.times : Tree ℝ Three) hy hz
  refine ⟨p, p0, fun v hv => ?_⟩
  rw [hp v hv, ← L, O.names _ t eighth v ⟨_, by rw [L]; exact hu⟩ eighth_keeps (fun x => by rw [L]; exact e x) hv]

/-- **Asking both ports of one `×` for the same number is the question with three outcomes.** What is left is `k²`, `1/k²` or `−1`, and an eighth of a turn makes that `−Y`, `Y` and `0`. -/
theorem asks_of_times (O : Odds D A) {K J} (Q : Asked D A .times K J) : Asks D A := fun k hk => by
  have k0 : k ≠ 0 := by linarith
  have d : k ^ 2 - 1 ≠ 0 := by nlinarith
  have yk : (![k, 1] : Fin 2 → ℝ) ≠ 0 := ne_left k0
  have ok : (![-1, k] : Fin 2 → ℝ) ≠ 0 := ne_right k0
  obtain ⟨p₁, q₁, h₁⟩ := seen O Q (third_settles hk) yk yk (by simpa using k0) (l := -(k ^ 2 - 1)) (neg_ne_zero.2 d) (fun a b => by simp; field_simp; ring)
  obtain ⟨p₂, q₂, h₂⟩ := seen O Q (num_settles 0) yk ok (by simpa using k0) (l := 2 * k) (by simpa using k0) (fun a b => by simp; ring)
  obtain ⟨p₃, q₃, h₃⟩ := seen O Q (num_settles 0) ok yk (by simpa using k0) (l := 2 * k) (by simpa using k0) (fun a b => by simp; ring)
  obtain ⟨p₄, q₄, h₄⟩ := seen O Q (second_settles hk) ok ok (by simp) (l := k ^ 2 - 1) d (fun a b => by simp; field_simp; ring)
  refine ⟨p₂ + p₃, p₄, p₁, add_nonneg q₂ q₃, q₄, q₁, fun u hu => ?_⟩
  set v : Fin 2 → ℝ := ![u 0 - u 1, u 0 + u 1] with hv
  have e : eighth *ᵥ v = u := by rw [eighth_at]; ext i; fin_cases i <;> simp [hv]
  have v0 : v ≠ 0 := fun h => hu (by rw [← e, h, Matrix.mulVec_zero])
  have a := Q.one_first _ v yk v0
  have b := Q.one_second _ _ v yk yk v0
  have c := Q.one_second _ _ v ok yk v0
  have n := O.names_alone eighth v eighth_keeps v0
  rw [opp_k] at a b c
  rw [h₁ v v0, h₂ v v0, e] at b
  rw [h₃ v v0, h₄ v v0, e] at c
  rw [e] at n
  rw [first]
  linear_combination a + b + c - n

/-- **The squared rule, from one `×` at the near end.** -/
theorem squared_rule_of_times (O : Odds D A) {K J} (Q : Asked D A .times K J) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_chains O (asks_of_times O Q) w0 h hv

/-- The squared rule meets it. -/
theorem born_times : ∃ K J, Asked born (fun _ => 1 / 2) .times K J :=
  ⟨_, _, born_steps (.meet ![1, 0] (by simp [Filter.sq])) fun y z v _ _ _ => filter_is_times y z v⟩

/-- **A plain `+` cannot be asked in this way**, once the squared rule holds: the far end would not stay as it was. -/
theorem no_plus (O : Odds D A) (H : Asks D A) : ¬ ∃ K J, Asked D A .plus K J := by
  rintro ⟨K, J, Q⟩
  have found : ∀ y z w : Fin 2 → ℝ, y ≠ 0 → z ≠ 0 → w ≠ 0 → y 0 * z 1 + y 1 * z 0 = w 0 → y 1 * z 1 = w 1 → ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → J y z v = t * share w v := by
    intro y z w hy hz hw e0 e1
    have L := left_says (.plus : Tree ℝ Three) hy hz
    have s : ∀ v, left .plus y z v ↔ Same w v := fun v => by
      rw [plus_left, Same, ← e0, ← e1]; constructor <;> intro h <;> linear_combination h
    obtain ⟨t, t0, ht⟩ := Q.found y z hy hz ⟨opp w, Polarizers.opp_ne hw, fun h => by
      have := (s _).1 h
      have q := sq_pos hw
      simp [Same, opp] at this
      nlinarith⟩
    refine ⟨t, t0, fun v hv => ?_⟩
    rw [ht v hv, ← L, squared_rule_of_chains O H hw (fun v => by rw [L]; exact s v) hv, share]
  have p : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have m : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have z : (![0, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have f : (![-1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left (by norm_num)
  have i : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have oz : opp ![0, 1] = ![-1, 0] := by ext i; fin_cases i <;> simp [opp]
  obtain ⟨a, a0, ha⟩ := found _ _ ![1, 1] p z p (by simp) (by simp)
  obtain ⟨b, b0, hb⟩ := found _ _ ![-1, 0] p f f (by simp) (by simp)
  obtain ⟨c, c0, hc⟩ := found _ _ ![-1, 1] m z m (by simp) (by simp)
  obtain ⟨d, d0, hd⟩ := found _ _ ![-1, 0] m f f (by simp) (by simp)
  obtain ⟨a', a0', ha'⟩ := found _ _ ![2, 1] p p (ne_right one_ne_zero) (by norm_num) (by simp)
  obtain ⟨b', b0', hb'⟩ := found _ _ ![0, 1] p m z (by simp) (by simp)
  have all : ∀ v, v ≠ 0 → a * share ![1, 1] v + b * share ![-1, 0] v + (c * share ![-1, 1] v + d * share ![-1, 0] v) = 1 / 2 := fun v hv => by
    have x := Q.one_first _ v p hv
    have y := Q.one_second _ _ v p z hv
    have w := Q.one_second _ _ v m z hv
    rw [opp_one, half O hv] at x
    rw [oz, ha v hv, hb v hv] at y
    rw [oz, hc v hv, hd v hv] at w
    rw [y, w, x]
  have again : ∀ v, v ≠ 0 → a' * share ![2, 1] v + b' * share ![0, 1] v = a * share ![1, 1] v + b * share ![-1, 0] v := fun v hv => by
    have y := Q.one_second _ _ v p z hv
    have w := Q.one_second _ _ v p p hv
    rw [oz, ha v hv, hb v hv] at y
    rw [opp_one, ha' v hv, hb' v hv] at w
    rw [y, w]
  have e1 := all _ i
  have e2 := all _ z
  have e3 := all _ p
  have e4 := again _ p
  have e5 := again _ m
  norm_num [share] at e1 e2 e3 e4 e5
  linarith
end

/-! ## What is assumed now -/

/-- `Written` of `Histories.lean` with one `×` in place of every filter step. `K T y v` and `J T y z v` are the odds of what the records say. -/
structure WrittenTimes (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ)
    (K : Tree ℝ Three → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (J : Tree ℝ Three → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  /-- What is written is not changed by what comes later: the far end was asked first, and then a `×` was joined to the near end and asked. -/
  later : ∀ y v, y ≠ 0 → v ≠ 0 → K (farFirst .times) y v + K (farFirst .times) (opp y) v = A v
  /-- The odds belong to what the graph says. -/
  says_first : ∀ T T', Agree T T' → ∀ y v, y ≠ 0 → v ≠ 0 → K T y v = K T' y v
  /-- The second port of the `×` gives exactly one of a value and its opposite. -/
  one : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → J (nearFirst .times) y z v + J (nearFirst .times) y (opp z) v = K (nearFirst .times) y v
  /-- What the graph settles never occurs. -/
  never : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → left (nearFirst .times) y z v → J (nearFirst .times) y z v = 0
  /-- What was found at the near end acts as ports that hold it. -/
  found : ∀ y z, y ≠ 0 → z ≠ 0 → (∃ u, u ≠ 0 ∧ ¬ left .times y z u) → ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → J (nearFirst .times) y z v = t * D (left .times y z) v

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ}

/-- **It asks for less than `Written` did.** -/
theorem times_of_written {K J} (W : Written D A K J) : WrittenTimes D A K J where
  later := W.later _ (.meet ![1, 0] (by simp [Filter.sq])) _ fun y z v _ _ _ => filter_is_times y z v
  says_first := W.says_first
  one := W.one _ (.meet ![1, 0] (by simp [Filter.sq])) _ fun y z v _ _ _ => filter_is_times y z v
  never := W.never _
  found := W.found _

theorem asked_of_written {K J} (W : WrittenTimes D A K J) : Asked D A .times (K (nearFirst .times)) (J (nearFirst .times)) where
  one_first y v hy hv := by
    rw [W.says_first _ _ (same_graph _) y v hy hv, W.says_first _ _ (same_graph _) (opp y) v (Polarizers.opp_ne hy) hv]
    exact W.later y v hy hv
  one_second := W.one
  never y z v hy hz hv l := W.never y z v hy hz hv ((nearFirst_says _ y z hv).2 l)
  found := W.found

/-- **The squared rule from the shorter list.** No filter step, no table and no adding is among the assumptions. -/
theorem squared_rule_of_written_times (O : Odds D A) {K J} (W : WrittenTimes D A K J) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_times O (asked_of_written W) w0 h hv

/-- The squared rule meets the list. -/
theorem born_written_times : ∃ K J, WrittenTimes born (fun _ => 1 / 2) K J := ⟨_, _, times_of_written born_written⟩

/-- **CHSH at `2 √2` from the shorter list.** -/
theorem chsh_of_written_times (O : Odds D A) {K J} (W : WrittenTimes D A K J) :
    (1 - 2 * Polarizers.pair D 0 (π / 8)) + (1 - 2 * Polarizers.pair D (π / 4) (π / 8)) + (1 - 2 * Polarizers.pair D (π / 4) (3 * π / 8))
      - (1 - 2 * Polarizers.pair D 0 (3 * π / 8)) = 2 * √2 :=
  Polarizers.chsh_check O (asks_of_times O (asked_of_written W))
end

/-! ## A record that is used twice -/

/-- What the filter at `1/0` leaves of light `v` and a record `m`, read with `z` at the light and `y` at the record. -/
def meeting (v m z y : Fin 2 → ℝ) : ℝ := reads y z (step ![1, 0] fun r i => m r * v i)

theorem meeting_eq (v m z y : Fin 2 → ℝ) : meeting v m z y = v 0 * z 0 * (y 0 * m 0 + y 1 * m 1) + v 1 * z 1 * (y 0 * m 1 + y 1 * m 0) := by
  simp [meeting, reads, step, Filter.along, dot, opp]; ring

/-- **The step on any light and any record is one graph without loops.** -/
theorem step_graph : ∃ T : Tree ℝ (Option Unit ⊕ Option Unit), ∀ v m z y, m ≠ 0 → y ≠ 0 →
    (T.fits (Sum.elim (at_ v fun _ => z) (at_ m fun _ => y)) ↔ meeting v m z y = 0) := by
  obtain ⟨G, hG⟩ := rename_three .times (L := !![1, 1; 1, -1]) (M := !![1, 1; 1, -1]) (N := !![-1, 1; 1, 1])
    (by norm_num [Matrix.det_fin_two]) (by norm_num [Matrix.det_fin_two]) (by norm_num [Matrix.det_fin_two])
  refine ⟨.join (turned .times) (turned G), fun v m z y hm hy => ?_⟩
  have p := fits_pair ![-(z 1 * v 1), z 0 * v 0] ![y 0 * m 0 + y 1 * m 1, y 0 * m 1 + y 1 * m 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p
  rw [meeting_eq, show v 0 * z 0 * (y 0 * m 0 + y 1 * m 1) + v 1 * z 1 * (y 0 * m 1 + y 1 * m 0) = 0 ↔
    -(z 1 * v 1) * (y 0 * m 1 + y 1 * m 0) - z 0 * v 0 * (y 0 * m 0 + y 1 * m 1) = 0 by constructor <;> intro e <;> linear_combination -e, ← p]
  simp only [Tree.fits]
  refine exists_congr fun w => and_congr_right fun w0 => and_congr ?_ ?_
  · change (turned .times).fits (at_ w (at_ v fun _ => z)) ↔ _
    rw [turned_fits]
    change left .times z v w ↔ _
    rw [times_left]; constructor <;> intro e <;> linear_combination e
  · change (turned G).fits (at_ w (at_ m fun _ => y)) ↔ _
    rw [turned_fits]
    change left G y m w ↔ _
    rw [hG y m w hy hm w0, times_left]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor <;> intro e
    · linear_combination e / 2
    · linear_combination 2 * e

/-- The filter met twice with the same record, read as "some values in the middle fit". -/
def Twice (v m z y : Fin 2 → ℝ) : Prop := ∃ w n : Fin 2 → ℝ, w ≠ 0 ∧ n ≠ 0 ∧ meeting v m w n = 0 ∧ meeting (opp w) (opp n) z y = 0

/-- **Read that way it does not undo itself.** Undone, the light and the record are as they were, so asking for just those has to come out. The graph says that it never does. -/
theorem not_undone {m : Fin 2 → ℝ} (hm : m ≠ 0) : Twice ![1, 0] m ![1, 0] m ∧ dot ![1, 0] ![1, 0] * dot m m ≠ 0 := by
  refine ⟨⟨![0, 1], m, ne_right one_ne_zero, hm, ?_, ?_⟩, ?_⟩
  · simp [meeting_eq]
  · simp [meeting_eq, opp]; ring
  · have := sq_pos hm
    simp [dot]; nlinarith

/-- What the first meeting leaves, and what the second makes of it. -/
def leaves (v m : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => meeting v m (Pi.single i 1) (Pi.single j 1)
def takes (z y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => meeting (opp (Pi.single i 1)) (opp (Pi.single j 1)) z y

/-- **It does undo itself if a loop counts as nothing when it returns after two rounds and not one.** -/
theorem undone_by_rounds (v m z y : Fin 2 → ℝ) : TwoRounds (loop (leaves v m) (takes z y)) ↔ dot z v * dot y m = 0 := by
  rw [← loop_iff two_ne_zero]
  have : added (leaves v m) (takes z y) = dot z v * dot y m := by
    simp [added, leaves, takes, meeting_eq, Ports.equal, Fin.sum_univ_two, dot, opp]; ring
  rw [this]

end Distinctions.Record
