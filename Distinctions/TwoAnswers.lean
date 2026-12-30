import Distinctions.Chains

/-!
# Why exactly one of the three outcomes occurs

`Chains.lean` assumes that its three outcomes make up one question. Here that is derived. The question is two ordinary ones, asked one after the other, and each has two answers:
a value or its opposite.

Give the near end one more port. The graph is `r / z + s / y = 1 / x` (`fork`): one `+` and three `×`, no loop, with `x` the shared port (`fork_fits`).

* **Is `y` equal to `0`, or to its opposite `1/0`?** At `1/0` the graph says `z = r x` (`at_far`). At `0` it says `x = 0` or `z = 0` (`at_zero`).
* **Then `z`.** After `1/0`: is it `1` or its opposite `−1`? These are outcomes 2 and 3, `x = 1/r` and `x = −1/r`. After `0`: is it `1/0`, or its opposite `0`? The first is
  outcome 1, `x = 0`. The second fits every `x`, so it never occurs.

So "exactly one of three" is "exactly one of a value and its opposite", used twice (`asks_of_forks`), and the squared rule follows (`squared_rule_of_two_answers`). No loop says that
the outcomes exclude each other, and no tables are added to say that they are all there is.

Assumed (`Asked`, `Forks`), besides `Odds`: a value found at a port acts as a port that holds it; what the graph settles never occurs; and for each `r` between `0` and `1` there is
*some* `s` for which asking at the near end leaves the far end as it was. **Which `s` is not put in: `r² + s² = 1` follows** (`size_forced`). The squared rule meets all of it
(`born_forks`).

For any other `s`, the graph alone already tilts the far end. `Undoing.lean` gets the right one from steps that can be undone. Ports still hold real numbers.
-/

namespace Distinctions.TwoAnswers

open Matrix Real Distinctions.Joining Distinctions.Chains

/-! ## The graph -/

section
variable {F : Type} [Field F]

theorem tree_scale {ι : Type} (T : Tree F (Option ι)) {l : F} (hl : l ≠ 0) (y : Fin 2 → F) (x : ι → Fin 2 → F) :
    T.fits (at_ (l • y) x) ↔ T.fits (at_ y x) := by
  obtain ⟨M, hM⟩ := tree_table T
  rw [hM, hM]
  refine resize hl ?_
  rw [split M (l • y), split M y]; simp; ring

/-- `z × w = a`, with `z` and `w` open. -/
def ratio (a : F) : Tree F (Option Unit) := feed (turned .times) (num a)

theorem ratio_fits (a : F) (y u : Fin 2 → F) : (ratio a).fits (at_ y fun _ => u) ↔ u 0 * y 0 - a * (u 1 * y 1) = 0 := by
  rw [ratio, feed_settled (num_settles a) _ (fun l y hl => tree_scale _ hl y _)]
  simp only [turned, Tree.fits, swap_at]
  simp [at_]
  constructor <;> intro h <;> linear_combination h

/-- One more port, put first. -/
def front (ι : Type) : ι ⊕ Unit ≃ Option ι :=
  ⟨fun o => o.elim some fun _ => none, fun o => o.elim (Sum.inr ()) Sum.inl, fun o => by rcases o with _ | _ <;> rfl, fun o => by cases o <;> rfl⟩

/-- Reach the first port through another graph. -/
def through {ι : Type} (S : Tree F (Option Unit)) (T : Tree F (Option ι)) : Tree F (Option ι) :=
  .name (front ι) (.join T S)

theorem through_fits {ι : Type} (S : Tree F (Option Unit)) (T : Tree F (Option ι)) (u : Fin 2 → F) (x : ι → Fin 2 → F) :
    (through S T).fits (at_ u x) ↔ ∃ y : Fin 2 → F, y ≠ 0 ∧ T.fits (at_ y x) ∧ S.fits (at_ y fun _ => u) := by
  have l : (at_ u x ∘ (front ι)) ∘ Sum.inl = x := rfl
  have r : (at_ u x ∘ (front ι)) ∘ Sum.inr = fun _ => u := rfl
  simp only [through, Tree.fits, l, r]

/-- Through `z × w = a`, the port holds `a / u`. -/
theorem through_ratio {ι : Type} {a : F} (ha : a ≠ 0) (T : Tree F (Option ι)) {u : Fin 2 → F} (hu : u ≠ 0) (x : ι → Fin 2 → F) :
    (through (ratio a) T).fits (at_ u x) ↔ T.fits (at_ ![a * u 1, u 0] x) := by
  rw [through_fits]
  constructor
  · rintro ⟨y, y0, hT, hS⟩
    rw [ratio_fits] at hS
    obtain ⟨l, hl, e⟩ : ∃ l : F, l ≠ 0 ∧ y = l • ![a * u 1, u 0] := by
      by_cases h : u 0 = 0
      · have u1 : u 1 ≠ 0 := fun e => hu (by ext i; fin_cases i <;> simp [h, e])
        have y1 : y 1 = 0 := by simpa [h, ha, u1] using hS
        have y0' : y 0 ≠ 0 := fun e => y0 (by ext i; fin_cases i <;> simp [y1, e])
        refine ⟨y 0 / (a * u 1), div_ne_zero y0' (mul_ne_zero ha u1), ?_⟩
        ext i; fin_cases i <;> simp [h, y1]
        field_simp
      · have y1 : y 1 ≠ 0 := fun e => y0 (by ext i; fin_cases i <;> simp [e]; simpa [e, h] using hS)
        refine ⟨y 1 / u 0, div_ne_zero y1 h, ?_⟩
        ext i; fin_cases i <;> simp <;> field_simp
        linear_combination hS
    rw [e] at hT
    exact (tree_scale T hl _ x).1 hT
  · intro h
    refine ⟨_, fun e => hu ?_, h, (ratio_fits _ _ _).2 (by simp; ring)⟩
    have a0 := congrFun e 0
    have a1 := congrFun e 1
    simp [ha] at a0 a1
    ext i; fin_cases i <;> simp [a0, a1]

/-- Exchange the first two ports. -/
def crossed (T : Tree F Three) : Tree F Three := .name (Equiv.swap none (some none)) T

theorem crossed_fits (T : Tree F Three) (x y z : Fin 2 → F) : (crossed T).fits (at_ x (at_ y fun _ => z)) ↔ T.fits (at_ y (at_ x fun _ => z)) := by
  have : (at_ x (at_ y fun _ : Unit => z)) ∘ (Equiv.swap none (some none)) = at_ y (at_ x fun _ => z) := by
    funext o
    rcases o with _ | _ | _
    · simp [at_]
    · simp [at_]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
  simp only [crossed, Tree.fits, this]

theorem turned_fits (T : Tree F Three) (x y z : Fin 2 → F) : (turned T).fits (at_ x (at_ y fun _ => z)) ↔ T.fits (at_ z (at_ y fun _ => x)) := by
  simp only [turned, Tree.fits, swap_at]

/-- **The graph** `s / y + r / z = 1 / x`, with the ports in the order `y`, `z`, `x`: one `+` and three `×`, no loop. -/
def fork (r s : F) : Tree F Three :=
  crossed (turned (through (ratio 1) (turned (through (ratio r) (crossed (through (ratio s) .plus))))))

theorem fork_fits {r s : F} (hr : r ≠ 0) (hs : s ≠ 0) {y z x : Fin 2 → F} (hy : y ≠ 0) (hz : z ≠ 0) (hx : x ≠ 0) :
    (fork r s).fits (at_ y (at_ z fun _ => x)) ↔ (s * y 1 * z 0 + r * y 0 * z 1) * x 0 - y 0 * z 0 * x 1 = 0 := by
  rw [fork, crossed_fits, turned_fits, through_ratio one_ne_zero _ hx, turned_fits, through_ratio hr _ hz, crossed_fits, through_ratio hs _ hy]
  simp [Tree.fits, at_]
  constructor <;> intro h <;> linear_combination h

/-- With plain numbers in the ports it is what it is called. -/
theorem fork_plain {r s y z x : F} (hr : r ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hx : x ≠ 0) :
    (fork r s).fits (at_ ![y, 1] (at_ ![z, 1] fun _ => ![x, 1])) ↔ s / y + r / z = 1 / x := by
  have n : ∀ a : F, (![a, 1] : Fin 2 → F) ≠ 0 := fun a e => by simpa using congrFun e 1
  rw [fork_fits hr hs (n _) (n _) (n _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- What a graph says at its last port once values are found at the other two. -/
def left (G : Tree F Three) (y z : Fin 2 → F) : (Fin 2 → F) → Prop := fun x => G.fits (at_ y (at_ z fun _ => x))

/-- It is what a graph says whose two ports hold those values. -/
theorem left_says (G : Tree F Three) {y z : Fin 2 → F} (hy : y ≠ 0) (hz : z ≠ 0) :
    (feed (feed G (.holds y hy)) (.holds z hz)).says = left G y z := by
  have key : ∀ {ι : Type} (T : Tree F (Option ι)) {w : Fin 2 → F} (h : w ≠ 0) x, (feed T (.holds w h)).fits x ↔ T.fits (at_ w x) := by
    intro ι T w h x
    rw [feed_fits]
    constructor
    · rintro ⟨u, u0, hT, e⟩
      have e' : w 0 * u 1 - w 1 * u 0 = 0 := e
      obtain ⟨l, hl, rfl⟩ : ∃ l : F, l ≠ 0 ∧ u = l • w := by
        by_cases w0 : w 0 = 0
        · have w1 : w 1 ≠ 0 := fun e => h (by ext i; fin_cases i <;> simp [w0, e])
          have a : u 0 = 0 := by simpa [w0, w1] using e'
          have b : u 1 ≠ 0 := fun e => u0 (by ext i; fin_cases i <;> simp [a, e])
          exact ⟨u 1 / w 1, div_ne_zero b w1, by ext i; fin_cases i <;> simp [a, w0]; field_simp⟩
        · have b : u 0 ≠ 0 := fun e => u0 (by ext i; fin_cases i <;> simp [e]; simpa [e, w0] using e')
          exact ⟨u 0 / w 0, div_ne_zero b w0, by ext i; fin_cases i <;> simp <;> field_simp; linear_combination e'⟩
      exact (tree_scale T hl w x).1 hT
    · exact fun hT => ⟨w, h, hT, show w 0 * w 1 - w 1 * w 0 = 0 by ring⟩
  funext x
  rw [Tree.says, key]
  exact propext (key G hy _)
end

/-! ## Two questions with two answers -/

/-- Ask at the first port of `G`, then at the second. `K y v` is how often the first gives `y` and the far end `v`, and `J y z v` how often they give `y`, `z` and `v`. -/
structure Asked (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) (G : Tree ℝ Three)
    (K : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop where
  /-- The first port gives a value or its opposite, and the far end stays as it was. -/
  one_first : ∀ y v, y ≠ 0 → v ≠ 0 → K y v + K (opp y) v = A v
  /-- After either, the second port gives a value or its opposite, and nothing else changes. -/
  one_second : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → J y z v + J y (opp z) v = K y v
  /-- What the graph settles never occurs. -/
  never : ∀ y z v, y ≠ 0 → z ≠ 0 → v ≠ 0 → left G y z v → J y z v = 0
  /-- A value found at a port acts as a port that holds it. -/
  found : ∀ y z, y ≠ 0 → z ≠ 0 → (∃ u, u ≠ 0 ∧ ¬ left G y z u) → ∃ t, 0 ≤ t ∧ ∀ v, v ≠ 0 → J y z v = t * D (left G y z) v

/-- For each `r` between `0` and `1`, some `s` leaves the far end as it was. -/
def Forks (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ s : ℝ, s ≠ 0 ∧ ∃ K J, Asked D A (fork r s) K J

theorem ne_left {a b : ℝ} (h : a ≠ 0) : (![a, b] : Fin 2 → ℝ) ≠ 0 := fun e => h (by simpa using congrFun e 0)
theorem ne_right {a b : ℝ} (h : b ≠ 0) : (![a, b] : Fin 2 → ℝ) ≠ 0 := fun e => h (by simpa using congrFun e 1)

/-- `y = 1/0`: the graph says `z = r x`. -/
theorem at_far {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {z x : Fin 2 → ℝ} (hz : z ≠ 0) (hx : x ≠ 0) :
    left (fork r s) ![1, 0] z x ↔ r * z 1 * x 0 - z 0 * x 1 = 0 := by
  rw [left, fork_fits hr hs (ne_left one_ne_zero) hz hx]; simp

/-- `y = 0`: the graph says `z = 0` or `x = 0`. -/
theorem at_zero {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {z x : Fin 2 → ℝ} (hz : z ≠ 0) (hx : x ≠ 0) :
    left (fork r s) ![0, 1] z x ↔ z 0 = 0 ∨ x 0 = 0 := by
  rw [left, fork_fits hr hs (ne_right one_ne_zero) hz hx]; simp [hs]

theorem opp_far : opp ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> simp [opp]
theorem opp_one : opp ![1, 1] = ![-1, 1] := by ext i; fin_cases i <;> simp [opp]

/-- Two graphs that agree on every value say the same. The pair `(0, 0)` is no value, and fits everything. -/
theorem left_eq {G : Tree ℝ Three} {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) {t : Tree ℝ Unit} (h : ∀ x, x ≠ 0 → (left G y z x ↔ t.says x)) :
    left G y z = t.says := by
  have zero : ∀ t : Tree ℝ Unit, t.says 0 := fun t => by
    obtain ⟨T, hT⟩ := tree_table t
    exact (hT _).2 (T.map_coord_zero () rfl)
  funext x
  by_cases hx : x = 0
  · subst hx; rw [← left_says G hy hz]; simp [zero]
  · exact propext (h x hx)

/-- **Exactly one of the three outcomes occurs, because each of two questions has two answers.** -/
theorem asks_of_forks {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (H : Forks D A) : Asks D A := by
  intro k hk
  have d : 0 < k ^ 2 - 1 := by nlinarith
  have p : 0 < k ^ 2 + 1 := by positivity
  set r := (k ^ 2 - 1) / (k ^ 2 + 1) with hr
  have r0 : 0 < r := div_pos d p
  have r1 : r < 1 := by rw [hr, div_lt_one p]; linarith
  have inv : (k ^ 2 + 1) / (k ^ 2 - 1) = 1 / r := by rw [hr, one_div_div]
  obtain ⟨s, hs, K, J, Q⟩ := H r r0 r1
  have far : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have zer : (![0, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have pos : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have neg : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have L1 : left (fork r s) ![0, 1] ![1, 0] = first.says := left_eq zer far fun x hx => by
    rw [at_zero r0.ne' hs far hx, first, num_settles 0 x]; simp [Same]
  have L2 : left (fork r s) ![1, 0] ![1, 1] = (second k).says := left_eq far pos fun x hx => by
    rw [at_far r0.ne' hs pos hx, second_settles hk x, inv]
    simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine resize (l := -r) (neg_ne_zero.2 r0.ne') ?_
    field_simp; ring
  have L3 : left (fork r s) ![1, 0] ![-1, 1] = (third k).says := left_eq far neg fun x hx => by
    rw [at_far r0.ne' hs neg hx, third_settles hk x, inv]
    simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine resize (l := -r) (neg_ne_zero.2 r0.ne') ?_
    field_simp; ring
  obtain ⟨t₁, p₁, h₁⟩ := Q.found _ _ zer far ⟨_, far, fun e => by simpa using (at_zero r0.ne' hs far far).1 e⟩
  obtain ⟨t₂, p₂, h₂⟩ := Q.found _ _ far pos ⟨_, zer, fun e => by simpa using (at_far r0.ne' hs pos zer).1 e⟩
  obtain ⟨t₃, p₃, h₃⟩ := Q.found _ _ far neg ⟨_, zer, fun e => by simpa using (at_far r0.ne' hs neg zer).1 e⟩
  refine ⟨t₁, t₂, t₃, p₁, p₂, p₃, fun v hv => ?_⟩
  -- the fourth never occurs
  have four : J ![0, 1] ![0, 1] v = 0 := Q.never _ _ v zer zer hv ((at_zero r0.ne' hs zer hv).2 (Or.inl (by simp)))
  have a := Q.one_first ![1, 0] v far hv
  have b := Q.one_second ![1, 0] ![1, 1] v far pos hv
  have c := Q.one_second ![0, 1] ![1, 0] v zer far hv
  rw [opp_far] at a c
  rw [opp_one] at b
  rw [← L1, ← L2, ← L3, ← h₁ v hv, ← h₂ v hv, ← h₃ v hv]
  linear_combination a + b + c - four

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A)
include O

/-- **The squared rule, from questions with two answers.** -/
theorem squared_rule_of_two_answers (H : Forks D A) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
  squared_rule_of_chains O (asks_of_forks H) w0 h hv

/-- How often two values are found is a square, up to a size that does not depend on the far end. -/
theorem found_square (H : Asks D A) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {K J} (Q : Asked D A (fork r s) K J) {y z : Fin 2 → ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ c : ℝ, ∀ v, v ≠ 0 → J y z v * (v 0 ^ 2 + v 1 ^ 2) = c * ((s * y 1 * z 0 + r * y 0 * z 1) * v 0 - y 0 * z 0 * v 1) ^ 2 := by
  set w : Fin 2 → ℝ := ![y 0 * z 0, s * y 1 * z 0 + r * y 0 * z 1] with hw
  by_cases w0 : w = 0
  · have a := congrFun w0 0
    have b := congrFun w0 1
    simp [hw] at a b
    refine ⟨0, fun v hv => ?_⟩
    rw [Q.never y z v hy hz hv ((fork_fits hr hs hy hz hv).2 (by rw [b]; rcases a with a | a <;> simp [a]))]; ring
  · have q := sq_pos w0
    have e : ∀ v, v ≠ 0 → (left (fork r s) y z v ↔ Same w v) := fun v hv => by
      rw [left, fork_fits hr hs hy hz hv]
      simp only [Same, hw, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linear_combination -h
    have o : opp w ≠ 0 := fun h => w0 (by
      have a := congrFun h 0
      have b := congrFun h 1
      simp [opp] at a b
      ext i; fin_cases i <;> simp [a, b])
    obtain ⟨t, -, ht⟩ := Q.found y z hy hz ⟨opp w, o, fun h => by
      have := (e _ o).1 h
      simp [Same, opp] at this
      nlinarith⟩
    have L : left (fork r s) y z = (Tree.holds w w0 : Tree ℝ Unit).says := left_eq hy hz fun v hv => (e v hv).trans Iff.rfl
    refine ⟨t / (w 0 ^ 2 + w 1 ^ 2), fun v hv => ?_⟩
    have qv := sq_pos hv
    rw [ht v hv, L, squared_rule_of_chains O H w0 (fun _ => Iff.rfl) hv]
    field_simp
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **The number `s` is not put in: `r² + s² = 1` follows.** -/
theorem size_forced (H : Asks D A) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {K J} (Q : Asked D A (fork r s) K J) : r ^ 2 + s ^ 2 = 1 := by
  have e1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have e2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  have e3 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := ne_left one_ne_zero
  have e4 : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
  -- one answer at `y`: its share does not depend on what is asked at `z`
  have side : ∀ a : ℝ, a ^ 2 = 1 → ∃ c : ℝ, ∀ v, v ≠ 0 →
      K ![a, 1] v * (v 0 ^ 2 + v 1 ^ 2) = c * ((s * v 0 - a * v 1) ^ 2 + r ^ 2 * v 0 ^ 2) := by
    intro a ha
    have ay : (![a, 1] : Fin 2 → ℝ) ≠ 0 := ne_right one_ne_zero
    have a0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
    obtain ⟨c₁, h₁⟩ := found_square O H hr hs Q ay e1
    obtain ⟨c₂, h₂⟩ := found_square O H hr hs Q ay e2
    obtain ⟨c₃, h₃⟩ := found_square O H hr hs Q ay e3
    obtain ⟨c₄, h₄⟩ := found_square O H hr hs Q ay e4
    have eq : ∀ v : Fin 2 → ℝ, v ≠ 0 → c₁ * (s * v 0 - a * v 1) ^ 2 + c₂ * (r * a * v 0) ^ 2 =
        c₃ * ((s + r * a) * v 0 - a * v 1) ^ 2 + c₄ * ((r * a - s) * v 0 + a * v 1) ^ 2 := fun v hv => by
      have p := Q.one_second _ _ v ay e1 hv
      have q := Q.one_second _ _ v ay e3 hv
      rw [opp_far] at p
      rw [opp_one] at q
      have x1 := h₁ v hv
      have x2 := h₂ v hv
      have x3 := h₃ v hv
      have x4 := h₄ v hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x1 x2 x3 x4
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * (p - q) - x1 - x2 + x3 + x4
    have f1 := eq _ e1
    have f2 := eq _ e2
    have f3 := eq _ e3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at f1 f2 f3
    have g : c₁ = c₃ + c₄ := by linear_combination f2 - (c₁ - c₃ - c₄) * ha
    have g2 : c₃ = c₄ := by
      have : r * (c₃ - c₄) = 0 := by linear_combination (f3 - f1 - f2) / 2 + s * a * g - r * (c₃ - c₄) * ha
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hr)
    have g3 : c₂ = c₁ := by
      have : r ^ 2 * (c₂ - c₁) = 0 := by
        rw [g, g2] at f1 ⊢
        linear_combination f1 - (r ^ 2 * c₂ - 2 * r ^ 2 * c₄) * ha
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hr))
    refine ⟨c₁, fun v hv => ?_⟩
    have p := Q.one_second _ _ v ay e1 hv
    rw [opp_far] at p
    have x1 := h₁ v hv
    have x2 := h₂ v hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x1 x2
    rw [g3] at x2
    linear_combination x1 + x2 - (v 0 ^ 2 + v 1 ^ 2) * p + c₁ * r ^ 2 * v 0 ^ 2 * ha
  obtain ⟨c, hc⟩ := side 1 (by norm_num)
  obtain ⟨d, hd⟩ := side (-1) (by norm_num)
  have tot : ∀ v : Fin 2 → ℝ, v ≠ 0 → c * ((s * v 0 - v 1) ^ 2 + r ^ 2 * v 0 ^ 2) + d * ((s * v 0 + v 1) ^ 2 + r ^ 2 * v 0 ^ 2) = (v 0 ^ 2 + v 1 ^ 2) / 2 := fun v hv => by
    have p := Q.one_first _ v e3 hv
    rw [opp_one, half O hv] at p
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * p - hc v hv - hd v hv
  have f1 := tot _ e1
  have f2 := tot _ e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at f1 f2
  linear_combination 2 * f1 - 2 * (r ^ 2 + s ^ 2) * f2
end

/-! ## The assumptions do not contradict each other -/

/-- The share of a pair of values and a far value: the square of the table. -/
noncomputable def shareJ (r s : ℝ) (y z v : Fin 2 → ℝ) : ℝ := ((s * y 1 * z 0 + r * y 0 * z 1) * v 0 - y 0 * z 0 * v 1) ^ 2 /
  (2 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)))

/-- The same, with nothing asked at `z`. -/
noncomputable def shareK (r s : ℝ) (y v : Fin 2 → ℝ) : ℝ := ((s * y 1 * v 0 - y 0 * v 1) ^ 2 + (r * y 0 * v 0) ^ 2) /
  (2 * ((y 0 ^ 2 + y 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)))

theorem born_asked {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : r ^ 2 + s ^ 2 = 1) : Asked born (fun _ => 1 / 2) (fork r s) (shareK r s) (shareJ r s) where
  one_first y v hy hv := by
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    have c : (opp y) 0 ^ 2 + (opp y) 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by simp [opp]; ring
    rw [shareK, shareK, c, ← add_div, div_eq_div_iff (by positivity) two_ne_zero]
    simp [opp]
    linear_combination 2 * (y 0 ^ 2 + y 1 ^ 2) * v 0 ^ 2 * h
  one_second y z v hy hz hv := by
    have a := (sq_pos hy).ne'
    have b := (sq_pos hv).ne'
    have d := (sq_pos hz).ne'
    have c : (opp z) 0 ^ 2 + (opp z) 1 ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by simp [opp]; ring
    rw [shareJ, shareJ, shareK, c, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    simp [opp]
    ring
  never y z v hy hz hv l := by
    rw [shareJ, (fork_fits hr hs hy hz hv).1 l]; simp
  found y z hy hz := by
    rintro ⟨u, u0, hu⟩
    rw [left, fork_fits hr hs hy hz u0] at hu
    set w : Fin 2 → ℝ := ![y 0 * z 0, s * y 1 * z 0 + r * y 0 * z 1] with hw
    have w0 : w ≠ 0 := fun e => hu (by
      have a := congrFun e 0
      have b := congrFun e 1
      simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at a b
      rw [a, b]; ring)
    have L : left (fork r s) y z = (Tree.holds w w0 : Tree ℝ Unit).says := left_eq hy hz fun v hv => by
      rw [left, fork_fits hr hs hy hz hv]
      change _ ↔ w 0 * v 1 - w 1 * v 0 = 0
      simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> intro h <;> linear_combination -h
    have a := sq_pos hy
    have d := sq_pos hz
    have q := sq_pos w0
    refine ⟨(w 0 ^ 2 + w 1 ^ 2) / (2 * ((y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2))), by positivity, fun v hv => ?_⟩
    have b := sq_pos hv
    rw [L, born_eq (R := (Tree.holds w w0 : Tree ℝ Unit).says) w0 (fun _ => Iff.rfl), share, shareJ]
    field_simp
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem born_forks : Forks born fun _ => 1 / 2 := fun r r0 r1 => by
  have p : 0 < 1 - r ^ 2 := by nlinarith
  exact ⟨√(1 - r ^ 2), (Real.sqrt_pos.2 p).ne', _, _, born_asked r0.ne' (Real.sqrt_pos.2 p).ne' (by rw [Real.sq_sqrt p.le]; ring)⟩

end Distinctions.TwoAnswers
