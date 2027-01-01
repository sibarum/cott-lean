import Distinctions.RecordReuse

/-!
# When a record can be replaced by a fresh one

A signal meets two records in the order A, B, A, B. Can the third meeting use a fresh record, and A be left alone? `U`, `V`, `W` are the turns of the signal between the meetings, and `S` and `T` those of A and B after their first meeting.
Each is a pair `(p, q)`, with `c = p² − q²` and `d = 2pq` for the cosine and sine of twice the turn, times its size `n`.

**Tests of the signal alone show nothing exactly when five products are zero** (`alone_iff`, `NoRoute`).

**Then A can be retired exactly when `S` or `T` is an eighth of a turn**, `|p| = |q|` (`retire_iff`). `retire_iff'` is the whole rule in one line.

**Why**: a reference adds one number to what can be seen, which is the opposite kind (`odds_eq`, `jointly_iff`). By `RecordReuse.lean` that is a product over the records: `c S * c T` with A used again, and `0` with a fresh record. The same
comparison works for any two circuits in which no record is met more than twice (`reference_rule`).

Only `alone_iff` adds up the two circuits in full (`gap`). The question and the example are from a note by Richard Goodman (Apoth3osis). That tests of parts do not settle the whole for real numbers is known (Hardy and Wootters).
-/

namespace Distinctions.ReuseRule

open Matrix Finset Function Distinctions.RecordReuse

/-! ## What a test can see -/

section
variable {P P' : Type} [Fintype P] [Fintype P']

/-- How much of the test `m` is found, over all final records. `m s a` is the weight of going in as `a` and out as `s`. -/
def odds (K : P → Matrix (Fin 2) (Fin 2) ℝ) (m : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ r, (∑ s, ∑ a, m s a * K r s a) ^ 2

/-- The signal goes in with the numbers `v` and is asked for `w`. -/
def single (v w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun s a => w s * v a

/-- The signal goes in together with a reference, in the joint state `v`, and both are asked for the joint answer `w`. -/
def joint {X : Type} [Fintype X] (v w : Fin 2 → X → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun s a => ∑ x, w s x * v a x

/-- No test of the signal alone tells the two apart. -/
def AgreeAlone (K : P → Matrix (Fin 2) (Fin 2) ℝ) (K' : P' → Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∀ v w, odds K (single v w) = odds K' (single v w)

/-- No test tells them apart, also with a reference of any size that stayed outside. -/
def AgreeJointly (K : P → Matrix (Fin 2) (Fin 2) ℝ) (K' : P' → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (v w : Fin 2 → X → ℝ), odds K (joint v w) = odds K' (joint v w)

/-- **Every test is made of tests of the signal alone, and of the opposite kind.** -/
theorem odds_eq (K : P → Matrix (Fin 2) (Fin 2) ℝ) (m : Matrix (Fin 2) (Fin 2) ℝ) :
    odds K m =
      (m 0 0 ^ 2 - m 0 0 * m 0 1 - m 0 0 * m 1 0 + (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![1, 0] ![1, 0]) +
      (m 0 1 ^ 2 - m 0 0 * m 0 1 - m 0 1 * m 1 1 + (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![0, 1] ![1, 0]) +
      (m 1 0 ^ 2 - m 1 0 * m 1 1 - m 0 0 * m 1 0 + (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![1, 0] ![0, 1]) +
      (m 1 1 ^ 2 - m 1 0 * m 1 1 - m 0 1 * m 1 1 + (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![0, 1] ![0, 1]) +
      (m 0 0 * m 0 1 - (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![1, 1] ![1, 0]) +
      (m 1 0 * m 1 1 - (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![1, 1] ![0, 1]) +
      (m 0 0 * m 1 0 - (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![1, 0] ![1, 1]) +
      (m 0 1 * m 1 1 - (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2) * odds K (single ![0, 1] ![1, 1]) +
      (m 0 0 * m 1 1 + m 0 1 * m 1 0) / 2 * odds K (single ![1, 1] ![1, 1]) + m.det * ∑ r, (K r).det := by
  simp only [odds, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp [single, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- **A reference adds one number to what can be seen**, and it is the opposite kind. -/
theorem jointly_iff {K : P → Matrix (Fin 2) (Fin 2) ℝ} {K' : P' → Matrix (Fin 2) (Fin 2) ℝ} (h : AgreeAlone K K') :
    AgreeJointly K K' ↔ ∑ r, (K r).det = ∑ r, (K' r).det := by
  constructor
  · intro j
    have e := j (Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have o : joint (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      (show joint (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 * 1ᵀ from rfl).trans (by simp)
    rw [o, odds_eq K, odds_eq K'] at e
    simp only [h _ _, Matrix.det_one, one_mul] at e
    linarith
  · intro d X _ v w
    rw [odds_eq K, odds_eq K', d]
    simp only [h _ _]

theorem alone_of_jointly {K : P → Matrix (Fin 2) (Fin 2) ℝ} {K' : P' → Matrix (Fin 2) (Fin 2) ℝ} (h : AgreeJointly K K') : AgreeAlone K K' := fun v w => by
  have e : joint (fun a (_ : Unit) => v a) (fun s _ => w s) = single v w := by ext s a; simp [joint, single]
  rw [← e]; exact h Unit _ _
end

/-- **The rule for any two circuits that agree on the signal alone**: compare the products of what each record lets through. -/
theorem reference_rule {R R' : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] {L : List (Step R)} {L' : List (Step R')} (ok : Twice L) (ok' : Twice L')
    (s : size L = size L') (s0 : size L ≠ 0) (h : AgreeAlone (sent L) (sent L')) :
    AgreeJointly (sent L) (sent L') ↔ ∏ i, table i L 0 0 = ∏ i, table i L' 0 0 := by
  have a := opposite_eq L ok
  have b := opposite_eq L' ok'
  unfold opposite at a b
  rw [jointly_iff h, a, b, ← s, mul_right_inj' s0]

/-! ## The two circuits -/

/-- The signal meets `0`, `1`, `k`, `1`. With `k = 0` the first record is used again, and with `k = 2` a fresh one takes its place. -/
def circuit (k : Fin 3) (U V W S T : ℝ × ℝ) : List (Step (Fin 3)) :=
  [.meet 0, .spin 0 S.1 S.2, .turn U.1 U.2, .meet 1, .spin 1 T.1 T.2, .turn V.1 V.2, .meet k, .turn W.1 W.2, .meet 1]

theorem up0 (a b c x : Fin 2) : update ![a, b, c] 0 x = ![x, b, c] := by ext i; fin_cases i <;> rfl
theorem up1 (a b c x : Fin 2) : update ![a, b, c] 1 x = ![a, x, c] := by ext i; fin_cases i <;> rfl
theorem up2 (a b c x : Fin 2) : update ![a, b, c] 2 x = ![a, b, x] := by ext i; fin_cases i <;> rfl
theorem at2 (a b c : Fin 2) : ![a, b, c] 2 = c := rfl
theorem blank3 (a b c : Fin 2) : ![a, b, c] = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by simp

theorem turn_at (p q : ℝ) (f : State (Fin 3)) (s : Fin 2) (r : Fin 3 → Fin 2) : act (.turn p q) f s r = ∑ x, turnBy p q s x * f x r := rfl
theorem meet_at (i : Fin 3) (f : State (Fin 3)) (s : Fin 2) (r : Fin 3 → Fin 2) : act (.meet i) f s r = f s (update r i (r i + s)) := rfl
theorem spin_at (i : Fin 3) (p q : ℝ) (f : State (Fin 3)) (s : Fin 2) (r : Fin 3 → Fin 2) : act (.spin i p q) f s r = ∑ x, turnBy p q (r i) x * f s (update r i x) := rfl

/-- The signal map of the circuit with A used again, when A ends at `x` and B at `y`. -/
def re (U V W S T : ℝ × ℝ) (x y s a : Fin 2) : ℝ := ∑ n, turnBy W.1 W.2 s n * ∑ m, turnBy V.1 V.2 n m * (turnBy U.1 U.2 m a * turnBy S.1 S.2 (x + n) a * turnBy T.1 T.2 (y + s) m)
/-- The same with a fresh record, which ends at `z`. -/
def fr (U V W S T : ℝ × ℝ) (x y z s a : Fin 2) : ℝ := turnBy W.1 W.2 s z * ∑ m, turnBy V.1 V.2 z m * (turnBy U.1 U.2 m a * turnBy S.1 S.2 x a * turnBy T.1 T.2 (y + s) m)
/-- The cosine and the sine of twice a turn, and its size. -/
def c (t : ℝ × ℝ) := t.1 ^ 2 - t.2 ^ 2
def d (t : ℝ × ℝ) := 2 * t.1 * t.2
def n (t : ℝ × ℝ) := t.1 ^ 2 + t.2 ^ 2

theorem two_steps (S : ℝ × ℝ) (a s x y z : Fin 2) : act (.spin 0 S.1 S.2) (act (.meet 0) (start a)) s ![x, y, z] = if s = a ∧ y = 0 ∧ z = 0 then turnBy S.1 S.2 x a else 0 := by
  simp only [spin_at, meet_at, start, up0, blank3, Fin.sum_univ_two, cons_val_zero]
  fin_cases s <;> fin_cases a <;> simp

theorem five_steps (U S T : ℝ × ℝ) (a s x y z : Fin 2) :
    act (.spin 1 T.1 T.2) (act (.meet 1) (act (.turn U.1 U.2) (act (.spin 0 S.1 S.2) (act (.meet 0) (start a))))) s ![x, y, z] =
      if z = 0 then turnBy U.1 U.2 s a * turnBy S.1 S.2 x a * turnBy T.1 T.2 y s else 0 := by
  have e : ∀ v, v + s = 0 ↔ v = s := by revert s; decide
  simp only [spin_at 1, meet_at 1, turn_at, up1, two_steps, cons_val_one, cons_val_zero, e, ite_and, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  split_ifs <;> ring

theorem reused (U V W S T : ℝ × ℝ) (x y z s a : Fin 2) : sent (circuit 0 U V W S T) ![x, y, z] s a = if z = 0 then re U V W S T x y s a else 0 := by
  simp only [sent, circuit, run, re, meet_at, turn_at, up0, up1, cons_val_one, cons_val_zero, five_steps]
  split_ifs <;> simp

theorem replaced (U V W S T : ℝ × ℝ) (x y z s a : Fin 2) : sent (circuit 2 U V W S T) ![x, y, z] s a = fr U V W S T x y z s a := by
  have e : ∀ n : Fin 2, z + n = 0 ↔ n = z := by revert z; decide
  simp only [sent, circuit, run, fr, meet_at, turn_at, up1, up2, at2, cons_val_one, cons_val_zero, five_steps, e]
  rw [sum_eq_single z] <;> simp +contextual

/-- Three records, one by one. -/
def three : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun a := ![a.1, a.2.1, a.2.2]
  invFun r := (r 0, r 1, r 2)
  left_inv a := rfl
  right_inv r := by ext i; fin_cases i <;> rfl
theorem sum_three (F : (Fin 3 → Fin 2) → ℝ) : ∑ r, F r = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  rw [← three.sum_comp, Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]; rfl

/-- **What the signal alone can show of the change.** -/
theorem gap (U V W S T : ℝ × ℝ) (v w : Fin 2 → ℝ) :
    2 * (∑ x, ∑ y, (∑ s, ∑ a, w s * re U V W S T x y s a * v a) ^ 2 - ∑ x, ∑ y, ∑ z, (∑ s, ∑ a, w s * fr U V W S T x y z s a * v a) ^ 2) =
      (v 0 ^ 2 + v 1 ^ 2) * ((w 0 ^ 2 - w 1 ^ 2) * (n T * (d S * c U * d V * d W)) + 2 * w 0 * w 1 * (d S * d U * c V * c W * c T)) +
      2 * v 0 * v 1 * (2 * w 0 * w 1 * (c S * c U * c V * c W * c T) - (w 0 ^ 2 - w 1 ^ 2) * (n T * (c S * d U * d V * d W))) -
      (v 0 ^ 2 - v 1 ^ 2) * (2 * w 0 * w 1) * (n U * (d S * d V * c W * d T)) := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  obtain ⟨u, u'⟩ := U; obtain ⟨b, b'⟩ := V; obtain ⟨e, e'⟩ := W; obtain ⟨f, f'⟩ := S; obtain ⟨t, t'⟩ := T
  simp only [re, fr, c, d, n, turnBy, Fin.sum_univ_two, two, add_zero, zero_add, of_apply, cons_val_zero, cons_val_one, cons_val']
  ring

theorem odds_gap (U V W S T : ℝ × ℝ) (v w : Fin 2 → ℝ) :
    2 * (odds (sent (circuit 0 U V W S T)) (single v w) - odds (sent (circuit 2 U V W S T)) (single v w)) =
      (v 0 ^ 2 + v 1 ^ 2) * ((w 0 ^ 2 - w 1 ^ 2) * (n T * (d S * c U * d V * d W)) + 2 * w 0 * w 1 * (d S * d U * c V * c W * c T)) +
      2 * v 0 * v 1 * (2 * w 0 * w 1 * (c S * c U * c V * c W * c T) - (w 0 ^ 2 - w 1 ^ 2) * (n T * (c S * d U * d V * d W))) -
      (v 0 ^ 2 - v 1 ^ 2) * (2 * w 0 * w 1) * (n U * (d S * d V * c W * d T)) := by
  rw [← gap]
  congr 2
  · simp only [odds, sum_three, reused, single]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [sum_eq_single 0 (fun z _ hz => by simp [hz]) (by simp)]
    congr 1
    exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => by simp; ring
  · simp only [odds, sum_three, replaced, single]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    congr 1
    exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => by ring

/-! ## The rule -/

/-- The five routes by which the signal alone can show the change. -/
def NoRoute (U V W S T : ℝ × ℝ) : Prop :=
  d S * c U * d V * d W = 0 ∧ c S * d U * d V * d W = 0 ∧ d S * d U * c V * c W * c T = 0 ∧ c S * c U * c V * c W * c T = 0 ∧ d S * d V * c W * d T = 0

theorem alone_iff {U V W S T : ℝ × ℝ} (hU : n U ≠ 0) (hT : n T ≠ 0) :
    AgreeAlone (sent (circuit 0 U V W S T)) (sent (circuit 2 U V W S T)) ↔ NoRoute U V W S T := by
  constructor
  · intro h
    have g : ∀ v w, _ := fun v w => odds_gap U V W S T v w
    simp only [h _ _, sub_self, mul_zero] at g
    have g1 := g ![1, 0] ![1, 0]
    have g2 := g ![1, 1] ![1, 0]
    have g3 := g ![1, 0] ![1, 1]
    have g4 := g ![0, 1] ![1, 1]
    have g5 := g ![1, 1] ![1, 1]
    simp only [cons_val_zero, cons_val_one] at g1 g2 g3 g4 g5
    have a : n T * (d S * c U * d V * d W) = 0 := by linarith
    have b : n T * (c S * d U * d V * d W) = 0 := by linarith
    have e : n U * (d S * d V * c W * d T) = 0 := by linarith
    exact ⟨(mul_eq_zero.1 a).resolve_left hT, (mul_eq_zero.1 b).resolve_left hT, by linarith, by linarith, (mul_eq_zero.1 e).resolve_left hU⟩
  · rintro ⟨a, b, e, f, g⟩ v w
    have := odds_gap U V W S T v w
    rw [a, b, e, f, g] at this
    linarith

theorem circuit_twice (k : Fin 3) (hk : k = 0 ∨ k = 2) (U V W S T : ℝ × ℝ) : Twice (circuit k U V W S T) := by
  rcases hk with rfl | rfl <;> simp [circuit, Twice, met]

/-- **Used again, the two records let `c S` and `c T` through. With a fresh record nothing of the opposite kind gets through.** -/
theorem through_reused (U V W S T : ℝ × ℝ) : ∏ i, table i (circuit 0 U V W S T) 0 0 = c S * c T := by
  rw [Fin.prod_univ_three, factor_twice (p := S.1) (q := S.2) (by simp [circuit, own]), factor_twice (p := T.1) (q := T.2) (by simp [circuit, own]),
    factor_none (by simp [circuit, own]), mul_one, c, c]
theorem through_replaced (U V W S T : ℝ × ℝ) : ∏ i, table i (circuit 2 U V W S T) 0 0 = 0 :=
  prod_eq_zero (mem_univ 2) (factor_once (by simp [circuit, own]))

theorem c_zero (t : ℝ × ℝ) : c t = 0 ↔ |t.1| = |t.2| := by rw [c, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-- **When the signal alone shows nothing, the first record can be retired exactly when `S` or `T` is an eighth of a turn.** -/
theorem retire_iff {U V W S T : ℝ × ℝ} (hU : n U ≠ 0) (hV : n V ≠ 0) (hW : n W ≠ 0) (h : AgreeAlone (sent (circuit 0 U V W S T)) (sent (circuit 2 U V W S T))) :
    AgreeJointly (sent (circuit 0 U V W S T)) (sent (circuit 2 U V W S T)) ↔ |S.1| = |S.2| ∨ |T.1| = |T.2| := by
  rw [reference_rule (circuit_twice 0 (.inl rfl) ..) (circuit_twice 2 (.inr rfl) ..) (by simp [circuit, size])
    (by simpa [circuit, size, n] using ⟨hU, hV, hW⟩) h, through_reused, through_replaced, mul_eq_zero, c_zero, c_zero]

/-- **The whole rule**, without assuming that the signal alone shows nothing. -/
theorem retire_iff' {U V W S T : ℝ × ℝ} (hU : n U ≠ 0) (hV : n V ≠ 0) (hW : n W ≠ 0) (hT : n T ≠ 0) :
    AgreeJointly (sent (circuit 0 U V W S T)) (sent (circuit 2 U V W S T)) ↔ NoRoute U V W S T ∧ (|S.1| = |S.2| ∨ |T.1| = |T.2|) := by
  rw [← alone_iff hU hT]
  exact ⟨fun h => ⟨alone_of_jointly h, (retire_iff hU hV hW (alone_of_jointly h)).1 h⟩, fun h => (retire_iff hU hV hW h.1).2 h.2⟩

/-- The example `(H, I, H, P, P)` of the note: alone they agree, and with a reference they do not. -/
theorem example_differs : AgreeAlone (sent (circuit 0 (1, 1) (1, 0) (1, 1) (3, 4) (3, 4))) (sent (circuit 2 (1, 1) (1, 0) (1, 1) (3, 4) (3, 4))) ∧
    ¬ AgreeJointly (sent (circuit 0 (1, 1) (1, 0) (1, 1) (3, 4) (3, 4))) (sent (circuit 2 (1, 1) (1, 0) (1, 1) (3, 4) (3, 4))) := by
  constructor
  · rw [alone_iff (by norm_num [n]) (by norm_num [n])]; norm_num [NoRoute, c, d]
  · rw [retire_iff' (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) (by norm_num [n])]; norm_num [abs_of_pos]

/-- With `S` changed to `H` they agree. -/
theorem example_agrees : AgreeJointly (sent (circuit 0 (1, 1) (1, 0) (1, 1) (1, 1) (3, 4))) (sent (circuit 2 (1, 1) (1, 0) (1, 1) (1, 1) (3, 4))) := by
  rw [retire_iff' (by norm_num [n]) (by norm_num [n]) (by norm_num [n]) (by norm_num [n])]; norm_num [NoRoute, c, d]

end Distinctions.ReuseRule
