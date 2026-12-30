import Distinctions.OnePort

/-!
# One whole graph, and what survives of the case for `i`

`OnePort.lean` finds two loops, made from `0` and `1`, that keep the same opposite and whose order matters. Each was checked at its own port. Here they are put in one graph, with the loop
that gives `i` and the tree that makes their numbers.

**When a constraint is a link.** `x + y = s` leads from `x` to `y` only once `s` is held. A value found at a port acts as a port that holds it, which is assumed already (`Asked.found` in
`TwoAnswers.lean`). So ask the first loop: it gives `i` or `−i`. That settles `s` and `p`, and then the second pair of loops is made of links.

**Opposites: the whole graph passes** (`opposites_everywhere`), for either answer. The two answers are each other's opposites (`answers_opposite`), as they are for every loop that keeps an
opposite (`fits_opposite`).

**Values: it fails.** No value at the shared port fits both loops (`nothing_fits`). This is not bad luck:

* Two different loops that keep the same opposite never fit a common value (`no_common`).
* If any steps keep one opposite and one value, their order does not matter (`one_value_one_axis`).

So **a graph that holds together never has turns about two axes at a port**, and they cannot be the reason for `i`. Two such loops are instead two questions about one port that cannot both have an
answer.

**What survives is simpler.** With real numbers, a loop that keeps an opposite and that some value fits leaves every value alone, or its two routes add to `0`, as for a mirror
(`real_closed`). So with real ports, a graph that holds together and whose probes agree on odds has no other open loops. One loop is enough to need `i`, and with `i` one loop is fine:
it has two answers, each other's opposites (`one_loop_fine`).
-/

namespace Distinctions.OneGraph

open Matrix Distinctions.OnePort ComplexConjugate
open Complex (I)

/-! ## What a loop's answers are -/

theorem along {v w : CVal} (hv : v ≠ 0) (h : cross v w = 0) : ∃ a : ℂ, w = a • v := by
  rw [cross] at h
  by_cases v0 : v 0 = 0
  · have v1 : v 1 ≠ 0 := fun v1 => hv (by ext i; fin_cases i <;> simp [v0, v1])
    have w0 : w 0 = 0 := (mul_eq_zero.1 (show v 1 * w 0 = 0 by rw [v0] at h; linear_combination -h)).resolve_left v1
    exact ⟨w 1 / v 1, by ext i; fin_cases i <;> simp [v0, w0, v1]⟩
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [v0]
    · change w 1 = w 0 / v 0 * v 1
      field_simp; linear_combination h

theorem opp_ne {J : CTable} (hJ : Opposite J) {v : CVal} (hv : v ≠ 0) : J *ᵥ bar v ≠ 0 := fun e => hJ.other v hv (by rw [e]; simp [cross])

/-- **If a value fits, so does its opposite.** -/
theorem fits_opposite {S J : CTable} (hJ : Opposite J) (k : Keeps S J) {v : CVal} (hv : v ≠ 0) {a : ℂ} (a0 : a ≠ 0) (h : S *ᵥ v = a • v) :
    ∃ b : ℂ, S *ᵥ (J *ᵥ bar v) = b • (J *ᵥ bar v) := by
  have e : bar (S *ᵥ v) = conj a • bar v := by rw [h]; ext i; simp [bar]
  have c := k v
  rw [e, Matrix.mulVec_smul] at c
  refine along (opp_ne hJ hv) (mul_left_cancel₀ ((map_ne_zero conj).2 a0) ?_)
  simp only [cross, Pi.smul_apply, smul_eq_mul] at c ⊢
  linear_combination -c

/-- **Steps that keep one opposite and one value can be made in either order.** -/
theorem one_value_one_axis {S T J : CTable} (hJ : Opposite J) (kS : Keeps S J) (kT : Keeps T J) {v : CVal} (hv : v ≠ 0) {a b : ℂ} (a0 : a ≠ 0) (b0 : b ≠ 0)
    (hS : S *ᵥ v = a • v) (hT : T *ᵥ v = b • v) : S * T = T * S := by
  obtain ⟨a', hS'⟩ := fits_opposite hJ kS hv a0 hS
  obtain ⟨b', hT'⟩ := fits_opposite hJ kT hv b0 hT
  have d := hJ.other v hv
  set w := J *ᵥ bar v
  have p : (S * T - T * S) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, hT, Matrix.mulVec_smul, Matrix.mulVec_smul, hS, hT, smul_smul, smul_smul, mul_comm, sub_self]
  have q : (S * T - T * S) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS', hT', Matrix.mulVec_smul, Matrix.mulVec_smul, hS', hT', smul_smul, smul_smul, mul_comm, sub_self]
  rw [← sub_eq_zero]
  set M := S * T - T * S
  rw [cross] at d
  ext i j
  have p' := congrFun p i
  have q' := congrFun q i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at p' q'
  apply mul_right_cancel₀ d
  fin_cases j
  · change M i 0 * _ = 0 * _; linear_combination w 1 * p' - v 1 * q'
  · change M i 1 * _ = 0 * _; linear_combination v 0 * q' - w 0 * p'

/-- What fits a loop. -/
theorem turn_fits (s p x : ℂ) : cross ![x, 1] (turn s p *ᵥ ![x, 1]) = 0 ↔ ∃ y, x + y = s ∧ x * y = p := by
  simp [cross, turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · exact fun h => ⟨s - x, by ring, by linear_combination -h⟩
  · rintro ⟨y, a, b⟩; linear_combination x * a - b

/-- **Two different loops that keep the same opposite never fit a common value.** -/
theorem no_common {s p s' p' x y y' : ℂ} {J : CTable} (hJ : Opposite J) (hp : p ≠ 0) (k : Keeps (turn s p) J) (k' : Keeps (turn s' p') J)
    (h : x + y = s ∧ x * y = p) (h' : x + y' = s' ∧ x * y' = p') : s = s' ∧ p = p' := by
  have x0 : x ≠ 0 := fun e => hp (by rw [← h.2, e, zero_mul])
  have hv : (![x, 1] : CVal) ≠ 0 := fun e => by simpa using congrFun e 1
  have f : ∀ {s p y : ℂ}, x + y = s ∧ x * y = p → turn s p *ᵥ ![x, 1] = x • ![x, 1] := fun {s p y} h => by
    ext i; fin_cases i
    · simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination x * -h.1 + h.2
    · simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have c := one_value_one_axis hJ k k' hv x0 x0 (f h) (f h')
  have a := congrFun (congrFun c 1) 0
  have b := congrFun (congrFun c 1) 1
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two] at a b
  exact ⟨a.symm, b.symm⟩

/-! ## The whole graph -/

/-- A link takes the opposites of one node to those of the next. -/
def Takes (S J J' : CTable) : Prop := ∀ v, cross (S *ᵥ (J *ᵥ bar v)) (J' *ᵥ bar (S *ᵥ v)) = 0

/-- Past a `+` with `c` in its big port, from `x` to `c − x`. -/
def less (c : ℂ) : CTable := !![-1, c; 0, 1]
/-- Past a `×` with `c` in its big port, from `x` to `c / x`. -/
def part (c : ℂ) : CTable := !![0, c; 1, 0]

/-- Round `x + y = s`, `x × y = p`. -/
theorem less_part (s p : ℂ) : less s * part p = turn s p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [less, part, turn, Matrix.mul_apply, Fin.sum_univ_two]

/-- `s` and `p`, from the answer `e` of the first loop: `s = 2 / (2 − e)` and `p = 2 s − 1`. -/
noncomputable def sOf (e : ℂ) : ℂ := 2 / (2 - e)
noncomputable def pOf (e : ℂ) : ℂ := 1 - (2 - 2 * (sOf e))

theorem first_loop (e : ℂ) : (∃ y, e + y = 0 ∧ e * y = 1) ↔ e = I ∨ e = -I := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Complex.I_sq]
  constructor
  · rintro ⟨y, a, b⟩; linear_combination e * a - b
  · exact fun h => ⟨-e, by ring, by linear_combination -h⟩

theorem answer {e : ℂ} (h : e = I ∨ e = -I) : e ^ 2 = -1 ∧ conj e = -e ∧ sOf e = (4 + 2 * e) / 5 ∧ pOf e = (3 + 4 * e) / 5 := by
  have q : e ^ 2 = -1 := by rcases h with rfl | rfl <;> simp
  have c : conj e = -e := by rcases h with rfl | rfl <;> simp
  have n : (2 - e : ℂ) ≠ 0 := fun n => by
    have : e = 2 := by linear_combination -n
    rw [this] at q; norm_num at q
  have s : sOf e = (4 + 2 * e) / 5 := by rw [sOf, div_eq_div_iff n (by norm_num)]; linear_combination 2 * q
  exact ⟨q, c, s, by rw [pOf, s]; ring⟩

theorem matches_before : sOf I = s₁ ∧ pOf I = p₁ := ⟨rfl, by rw [(answer (.inl rfl)).2.2.2, p₁_eq]⟩

/-- **Every node of the whole graph has an opposite, and all the links agree on them**, whichever answer `e` the first loop gave. The nodes are `x, y` of the first loop; `a, s, d, p` on the way
from `x` to the two numbers; and the shared port `u`, with `w` in the loop of `1` and `1` and `v` in the loop of `s` and `p`. -/
theorem opposites_everywhere {e : ℂ} (h : e = I ∨ e = -I) :
    ∃ x y a s d d' p u v w : CTable, (Opposite x ∧ Opposite y ∧ Opposite a ∧ Opposite s ∧ Opposite d ∧ Opposite d' ∧ Opposite p ∧ Opposite u ∧ Opposite v ∧ Opposite w) ∧
      (Takes (less 0) x y ∧ Takes (part 1) x y) ∧
      (Takes (less 2) x a ∧ Takes (part 2) a s ∧ Takes !![2, 0; 0, 1] s d ∧ Takes (less 2) d d' ∧ Takes (less 1) d' p) ∧
      (Takes (less 1) u w ∧ Takes (part 1) u w) ∧ (Takes (less (sOf e)) u v ∧ Takes (part (pOf e)) u v) := by
  obtain ⟨q, c, hs, hp⟩ := answer h
  have n : ∀ {t r : ℝ}, t * t < r → Complex.normSq (t : ℂ) < r := fun {t r} h => by rwa [Complex.normSq_ofReal]
  have np : Complex.normSq (-(pOf e) / 2) < 1 := by
    rw [hp]
    rcases h with rfl | rfl <;> · simp [Complex.normSq_apply]; norm_num
  refine ⟨opp (0 : ℝ) 1, opp (0 : ℝ) 1, opp (-2 : ℝ) 5, opp (-4 / 5 : ℝ) (4 / 5), opp (-8 / 5 : ℝ) (16 / 5), opp (-2 / 5 : ℝ) (4 / 5), opp (-3 / 5 : ℝ) 1, opp (-1 / 2 : ℝ) 1, opp (-(pOf e) / 2) 1,
    opp (-1 / 2 : ℝ) 1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact opp_opposite (n (by norm_num))
    | exact opp_opposite np
    | (intro v
       simp [cross, less, part, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
       ring1)
    | (intro v
       rw [hp]
       try rw [hs]
       simp [cross, less, part, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat, c]
       ring_nf
       try simp only [q]
       try ring_nf)

/-- The two answers of the first loop are opposites, and so are the two values each gives to `s` and to `p`. -/
theorem answers_opposite : cross (opp 0 1 *ᵥ bar ![I, 1]) ![-I, 1] = 0 ∧ cross (opp (-4 / 5) (4 / 5) *ᵥ bar ![sOf I, 1]) ![sOf (-I), 1] = 0 ∧
    cross (opp (-3 / 5) 1 *ᵥ bar ![pOf I, 1]) ![pOf (-I), 1] = 0 := by
  obtain ⟨-, -, s, p⟩ := answer (.inl rfl : I = I ∨ I = -I)
  obtain ⟨-, -, s', p'⟩ := answer (.inr rfl : -I = I ∨ -I = -I)
  have q := Complex.I_sq
  rw [s, s', p, p']
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat] <;> ring_nf <;> simp only [q] <;> norm_num

/-- **But no value at the shared port fits both loops.** -/
theorem nothing_fits {e : ℂ} (h : e = I ∨ e = -I) : ¬ ∃ u v w, (u + w = 1 ∧ u * w = 1) ∧ u + v = sOf e ∧ u * v = pOf e := by
  rintro ⟨u, v, w, ⟨a, b⟩, a', b'⟩
  obtain ⟨q, -, s, p⟩ := answer h
  rw [s] at a'; rw [p] at b'
  have k : u * (1 - 2 * e) = 2 - 4 * e := by linear_combination 5 * (u * a' - b') - 5 * (u * a - b)
  have n : (1 - 2 * e) ≠ 0 := fun n => by
    have : e = 1 / 2 := by linear_combination (-1 / 2) * n
    rw [this] at q; norm_num at q
  have u2 : u = 2 := mul_right_cancel₀ n (by linear_combination k)
  rw [u2] at a b
  have : (3 : ℂ) = 0 := by linear_combination 2 * a - b
  norm_num at this

/-! ## What survives -/

/-- **With real numbers, a loop that keeps an opposite and that some value fits is closed, or its two routes add to `0`.** -/
theorem real_closed {g : Probes.Step} {o : Probes.Opp} (k : g • o = o) {v : Probes.Val} (hv : v ≠ 0) (h : Probes.Fits g.1 v) : (∃ l : ℝ, g.1 = l • 1) ∨ g.1.trace = 0 := by
  by_contra c
  push Not at c
  exact Probes.loop_forbids hv h c.2 c.1 o k

/-- **With `i`, one loop is fine.** The graph with only the loop of `s` and `p` at the port has two values that fit, and they are opposites. -/
theorem one_loop_fine : (I + (4 - 3 * I) / 5 = sOf I ∧ I * ((4 - 3 * I) / 5) = pOf I) ∧ cross (opp (-1 / 2) 1 *ᵥ bar ![I, 1]) ![(4 - 3 * I) / 5, 1] = 0 := by
  obtain ⟨q, -, s, p⟩ := answer (.inl rfl : I = I ∨ I = -I)
  rw [s, p]
  refine ⟨⟨by ring, by linear_combination (-3 / 5) * q⟩, ?_⟩
  simp [cross, opp, bar, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
  ring_nf; simp only [q]; norm_num

end Distinctions.OneGraph
