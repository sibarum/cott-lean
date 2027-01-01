import Distinctions.LeftBehind

/-!
# What each record lets through

A signal meets records, each starting at `0`. A meeting flips the record when the signal is `1`. In between, the signal and the records turn. The records are not read. What is left of the signal?

`LeftBehind.lean` has four kinds of link: the same, the mirror, the crossed mirror and the opposite. **The opposite is the one that no turn changes** (`turn_opposite`), and the one that tests of the signal alone do not see (`ReuseRule.odds_eq`).
For a signal map with rows `(a, b)` and `(c, d)` it is `ad − bc`, summed over the final records (`opposite`).

**It is a product with one factor for each record** (`opposite_eq`), apart from the sizes of the turns. The factor looks at the steps of that record only (`own_table`):

* met once: `0` (`factor_once`);
* met twice, with the turn `(p, q)` in between: `p² − q²`, which is the cosine of twice the turn, times its size (`factor_twice`).

So neither the turns of the signal nor the order in which the records are met matter. The proof follows the opposite kind from the end of the circuit to its start, and never lists the histories of the records.

**The limit**: no record is met more than twice (`Twice`). With three meetings the turns of the signal do matter. That was seen in numbers and is not proved here. All numbers are real.

`ReuseRule.lean` uses this to say when a record can be replaced by a fresh one. The question is from Richard Goodman (Apoth3osis).
-/

namespace Distinctions.RecordReuse

open Matrix Finset Function Distinctions.LeftBehind

/-! ## Circuits -/

/-- A step of a circuit: the signal turns, it meets a record, or a record turns. -/
inductive Step (R : Type) where
  | turn (p q : ℝ)
  | meet (i : R)
  | spin (i : R) (p q : ℝ)

/-- The turn by the pair `(p, q)`, not divided by its size `√(p² + q²)`. -/
def turnBy (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p, q; -q, p]

/-- **A turn can pass the opposite kind** and leaves it as it was. -/
theorem turn_opposite (p q : ℝ) : turnBy p q * way (1, 1) = way (1, 1) * turnBy p q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnBy, way, Matrix.mul_apply, Fin.sum_univ_two]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- A number for each value of the signal and of all records. -/
abbrev State (R : Type) := Fin 2 → (R → Fin 2) → ℝ

/-- What a step does. A meeting flips the record when the signal is `1`. -/
def act : Step R → State R → State R
  | .turn p q, f => fun s r => ∑ x, turnBy p q s x * f x r
  | .meet i, f => fun s r => f s (update r i (r i + s))
  | .spin i p q, f => fun s r => ∑ x, turnBy p q (r i) x * f s (update r i x)

def run : List (Step R) → State R → State R
  | [], f => f
  | a :: L, f => run L (act a f)

/-- The signal starts at `a`, and all records at `0`. -/
def start (a : Fin 2) : State R := fun s r => if s = a ∧ r = 0 then 1 else 0

/-- The signal map that belongs to the final records `r`. -/
def sent (L : List (Step R)) (r : R → Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := fun s a => run L (start a) s r

/-! ## The fourth kind, followed from the end -/

/-- What two states read of the opposite kind, with a table `g i` between the two values of each record. -/
def reading (g : R → Matrix (Fin 2) (Fin 2) ℝ) (f h : State R) : ℝ :=
  ∑ r, ∑ r', (∏ i, g i (r i) (r' i)) * (f 0 r * h 1 r' - f 1 r * h 0 r')

/-- How often a record is met. -/
def met (i : R) : List (Step R) → ℕ
  | [] => 0
  | .meet j :: L => met i L + if j = i then 1 else 0
  | _ :: L => met i L

/-- No record is met more than twice, and none turns before its first meeting of two. -/
def Twice : List (Step R) → Prop
  | [] => True
  | .turn _ _ :: L => Twice L
  | .meet i :: L => met i L ≤ 1 ∧ Twice L
  | .spin i _ _ :: L => met i L ≤ 1 ∧ Twice L

/-- The sizes of the turns of the signal. -/
def size : List (Step R) → ℝ
  | [] => 1
  | .turn p q :: L => (p ^ 2 + q ^ 2) * size L
  | _ :: L => size L

/-- The table of one record, read from the end of the circuit. It looks at the steps of that record only. -/
def table (i : R) : List (Step R) → Matrix (Fin 2) (Fin 2) ℝ
  | [] => 1
  | .turn _ _ :: L => table i L
  | .meet j :: L => if j = i then (if met i L = 0 then table i L * !![0, 1; 1, 0] else table i L 0 1 • 1) else table i L
  | .spin j p q :: L => if j = i then (turnBy p q)ᵀ * table i L * turnBy p q else table i L

/-- The record `i` is still at `0`. -/
def Blank (i : R) (f : State R) : Prop := ∀ s r, r i ≠ 0 → f s r = 0

omit [Fintype R] in
theorem table_symm (i : R) (L : List (Step R)) : (∃ n : ℝ, met i L = 0 → table i L = n • 1) ∧ (met i L ≤ 1 → (table i L) 1 0 = table i L 0 1) := by
  induction L with
  | nil => exact ⟨⟨1, fun _ => by simp [table]⟩, fun _ => by simp [table]⟩
  | cons a L ih =>
    obtain ⟨⟨n, hn⟩, hs⟩ := ih
    cases a with
    | turn p q => exact ⟨⟨n, hn⟩, hs⟩
    | meet j =>
      by_cases e : j = i
      · refine ⟨⟨0, fun h => by simp [met, e] at h⟩, fun h => ?_⟩
        have z : met i L = 0 := by simp [met, e] at h; exact h
        simp [table, e, z, hn z, Matrix.mul_apply, Fin.sum_univ_two]
      · simpa [met, table, e] using ⟨⟨n, hn⟩, hs⟩
    | spin j p q =>
      by_cases e : j = i
      · refine ⟨⟨(p ^ 2 + q ^ 2) * n, fun h => ?_⟩, fun h => ?_⟩
        · simp only [table, e, if_true, hn h]
          ext x y; fin_cases x <;> fin_cases y <;> simp [turnBy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        · have := hs h
          simp [table, e, turnBy, Matrix.mul_apply, Fin.sum_univ_two, this]; ring
      · simpa [met, table, e] using ⟨⟨n, hn⟩, hs⟩

/-! Two ways to rename the values of one record in a sum. -/

theorem sum_flip (i : R) (F : (R → Fin 2) → ℝ) : ∑ r, F (update r i (r i + 1)) = ∑ r, F r :=
  Fintype.sum_bijective (fun r : R → Fin 2 => update r i (r i + 1))
    (Involutive.bijective fun r => by
      have : ∀ x : Fin 2, x + 1 + 1 = x := by decide
      simp [this]) _ _ fun _ => rfl

theorem sum_swap (i : R) (F : (R → Fin 2) → Fin 2 → ℝ) : ∑ r, ∑ x, F (update r i x) (r i) = ∑ r, ∑ x, F r x := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_bijective (fun a : (R → Fin 2) × Fin 2 => (update a.1 i a.2, a.1 i))
    (Involutive.bijective fun a => by simp) _ _ fun _ => rfl

/-- The product over the other records. -/
def rest (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (r r' : R → Fin 2) : ℝ := ∏ j ∈ univ.erase i, g j (r j) (r' j)

theorem split (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (r r' : R → Fin 2) : ∏ j, g j (r j) (r' j) = g i (r i) (r' i) * rest g i r r' :=
  (mul_prod_erase univ (fun j => g j (r j) (r' j)) (mem_univ i)).symm

theorem rest_left (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (r r' : R → Fin 2) (x : Fin 2) : rest g i (update r i x) r' = rest g i r r' :=
  prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
theorem rest_right (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (r r' : R → Fin 2) (x : Fin 2) : rest g i r (update r' i x) = rest g i r r' :=
  prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
theorem rest_new (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (m : Matrix (Fin 2) (Fin 2) ℝ) (r r' : R → Fin 2) : rest (update g i m) i r r' = rest g i r r' :=
  prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

/-- **A turn of the signal does nothing to the opposite kind**, apart from its size. -/
theorem reading_turn (g : R → Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ) (f h : State R) :
    reading g (act (.turn p q) f) (act (.turn p q) h) = (p ^ 2 + q ^ 2) * reading g f h := by
  simp only [reading, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
  simp [act, turnBy, Fin.sum_univ_two]; ring

/-- One half of a reading. -/
def half (g : R → Matrix (Fin 2) (Fin 2) ℝ) (u v : (R → Fin 2) → ℝ) : ℝ := ∑ r, ∑ r', (∏ i, g i (r i) (r' i)) * (u r * v r')

theorem reading_half (g : R → Matrix (Fin 2) (Fin 2) ℝ) (f h : State R) : reading g f h = half g (f 0) (h 1) - half g (f 1) (h 0) := by
  simp only [reading, half, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by ring

theorem half_right (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (u v : (R → Fin 2) → ℝ) :
    half g u (fun r => v (update r i (r i + 1))) = half (update g i (Matrix.of fun x y => g i x (y + 1))) u v := by
  have two : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_flip i]
  refine sum_congr rfl fun r' _ => ?_
  rw [split _ i, split _ i, rest_right, rest_new]; simp [two]

theorem half_left (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (u v : (R → Fin 2) → ℝ) :
    half g (fun r => u (update r i (r i + 1))) v = half (update g i (Matrix.of fun x y => g i (x + 1) y)) u v := by
  have two : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  unfold half
  rw [← sum_flip i]
  refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
  rw [split _ i, split _ i, rest_left, rest_new]; simp [two]

omit [Fintype R] in
theorem act_meet (i : R) (f : State R) : act (.meet i) f 0 = f 0 ∧ act (.meet i) f 1 = fun r => f 1 (update r i (r i + 1)) := by
  constructor <;> funext r <;> simp [act]

/-- **A turn of a record** changes the table of that record only. -/
theorem reading_spin (g : R → Matrix (Fin 2) (Fin 2) ℝ) (i : R) (p q : ℝ) (f h : State R) :
    reading g (act (.spin i p q) f) (act (.spin i p q) h) = reading (update g i ((turnBy p q)ᵀ * g i * turnBy p q)) f h := by
  have key : ∀ u v : (R → Fin 2) → ℝ, half g (fun r => ∑ x, turnBy p q (r i) x * u (update r i x)) (fun r => ∑ x, turnBy p q (r i) x * v (update r i x)) =
      half (update g i ((turnBy p q)ᵀ * g i * turnBy p q)) u v := fun u v => by
    have right : ∀ (g : R → Matrix (Fin 2) (Fin 2) ℝ) (u : (R → Fin 2) → ℝ), half g u (fun r => ∑ x, turnBy p q (r i) x * v (update r i x)) = half (update g i (g i * turnBy p q)) u v := fun g u => by
      refine sum_congr rfl fun r _ => ?_
      have := sum_swap i fun r' x => g i (r i) x * rest g i r r' * (u r * (turnBy p q x (r' i) * v r'))
      simp only [update_self, rest_right] at this
      calc _ = _ := sum_congr rfl fun r' _ => by rw [split _ i, mul_sum, mul_sum]
        _ = _ := this
        _ = _ := sum_congr rfl fun r' _ => by
          rw [split _ i, rest_new, update_self, Matrix.mul_apply, sum_mul, sum_mul]
          exact sum_congr rfl fun x _ => by ring
    have left : ∀ (g : R → Matrix (Fin 2) (Fin 2) ℝ) (v : (R → Fin 2) → ℝ), half g (fun r => ∑ x, turnBy p q (r i) x * u (update r i x)) v = half (update g i ((turnBy p q)ᵀ * g i)) u v := fun g v => by
      unfold half
      rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun r r' => _ * (u r * v r'))]
      refine sum_congr rfl fun r' _ => ?_
      have := sum_swap i fun r x => g i x (r' i) * rest g i r r' * (turnBy p q x (r i) * u r * v r')
      simp only [update_self, rest_left] at this
      calc _ = _ := sum_congr rfl fun r _ => by rw [split _ i, sum_mul, mul_sum]
        _ = _ := this
        _ = _ := sum_congr rfl fun r _ => by
          rw [split _ i, rest_new, update_self, Matrix.mul_apply, sum_mul, sum_mul]
          exact sum_congr rfl fun x _ => by simp only [Matrix.transpose_apply]; ring
    rw [right, left, update_self, update_idem, Matrix.mul_assoc]
  rw [reading_half, reading_half, ← key, ← key]; rfl

/-- **The last meeting with a record** marks it. -/
theorem reading_last {g : R → Matrix (Fin 2) (Fin 2) ℝ} {i : R} {n : ℝ} (e : g i = n • 1) (f h : State R) :
    reading g (act (.meet i) f) (act (.meet i) h) = reading (update g i (g i * !![0, 1; 1, 0])) f h := by
  rw [reading_half, reading_half, (act_meet i f).1, (act_meet i f).2, (act_meet i h).1, (act_meet i h).2, half_left, half_right]
  have two : (1 : Fin 2) + 1 = 0 := rfl
  have a : Matrix.of (fun x y => g i x (y + 1)) = g i * !![0, 1; 1, 0] := by
    rw [e]; ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, two]
  have b : Matrix.of (fun x y => g i (x + 1) y) = g i * !![0, 1; 1, 0] := by
    rw [e]; ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, two]
  rw [a, b]

/-- **The first meeting, with a blank record**, keeps only what the table has beside its diagonal. -/
theorem reading_first {g : R → Matrix (Fin 2) (Fin 2) ℝ} {i : R} (e : g i 1 0 = g i 0 1) {f h : State R} (hf : Blank i f) (hh : Blank i h) :
    reading g (act (.meet i) f) (act (.meet i) h) = reading (update g i (g i 0 1 • 1)) f h := by
  rw [reading_half, reading_half, (act_meet i f).1, (act_meet i f).2, (act_meet i h).1, (act_meet i h).2, half_left, half_right]
  have key : ∀ (m m' : Matrix (Fin 2) (Fin 2) ℝ) (u v : (R → Fin 2) → ℝ), m 0 0 = m' 0 0 → (∀ r, r i ≠ 0 → u r = 0) → (∀ r, r i ≠ 0 → v r = 0) →
      half (update g i m) u v = half (update g i m') u v := fun m m' u v hm hu hv =>
    sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by
      by_cases a : r i = 0
      · by_cases b : r' i = 0
        · rw [split _ i, split _ i, rest_new, rest_new, update_self, update_self, a, b, hm]
        · rw [hv r' b]; ring
      · rw [hu r a]; ring
  congr 1
  · exact key _ _ _ _ (by simp) (hf 0) (hh 1)
  · exact key _ _ _ _ (by simp [e]) (hf 1) (hh 0)

omit [Fintype R] in
theorem update_table (a : Step R) (L : List (Step R)) (i : R) (h : ∀ j, j ≠ i → table j (a :: L) = table j L) :
    update (fun j => table j L) i (table i (a :: L)) = fun j => table j (a :: L) := by
  funext j
  by_cases e : j = i
  · subst e; simp
  · rw [update_of_ne e, h j e]

/-- **The opposite kind, followed from the end to the start.** -/
theorem reading_run (L : List (Step R)) (ok : Twice L) : ∀ f h : State R, (∀ i, met i L = 2 → Blank i f ∧ Blank i h) →
    reading (fun _ => 1) (run L f) (run L h) = size L * reading (fun i => table i L) f h := by
  induction L with
  | nil => intro f h _; simp [run, size, table]
  | cons a L ih =>
    intro f h b
    cases a with
    | turn p q =>
      rw [run, run, ih ok, reading_turn]
      · simp only [size, table]; ring
      · intro i hi
        obtain ⟨x, y⟩ := b i hi
        exact ⟨fun s r hr => by simp [act, x _ r hr], fun s r hr => by simp [act, y _ r hr]⟩
    | meet i =>
      have others : ∀ j, j ≠ i → table j (.meet i :: L) = table j L := fun j hj => by simp [table, hj.symm]
      rw [run, run, ih ok.2]
      · simp only [size]
        congr 1
        rw [← update_table _ L i others]
        by_cases z : met i L = 0
        · obtain ⟨n, hn⟩ := (table_symm i L).1
          rw [reading_last (g := fun j => table j L) (hn z)]; simp [table, z]
        · have one : met i L = 1 := by have := ok.1; omega
          obtain ⟨x, y⟩ := b i (by simp [met, one])
          rw [reading_first (g := fun j => table j L) ((table_symm i L).2 ok.1) x y]; simp [table, one]
      · intro j hj
        have ne : j ≠ i := fun e => by subst e; have := ok.1; omega
        obtain ⟨x, y⟩ := b j (by simp [met, ne.symm, hj])
        exact ⟨fun s r hr => x _ _ (by rwa [update_of_ne ne]), fun s r hr => y _ _ (by rwa [update_of_ne ne])⟩
    | spin i p q =>
      have others : ∀ j, j ≠ i → table j (.spin i p q :: L) = table j L := fun j hj => by simp [table, hj.symm]
      rw [run, run, ih ok.2, reading_spin]
      · simp only [size]
        rw [← update_table _ L i others]; simp [table]
      · intro j hj
        have ne : j ≠ i := fun e => by subst e; have := ok.1; omega
        obtain ⟨x, y⟩ := b j hj
        exact ⟨fun s r hr => sum_eq_zero fun v _ => by rw [x _ _ (show update r i v j ≠ 0 by rwa [update_of_ne ne]), mul_zero],
          fun s r hr => sum_eq_zero fun v _ => by rw [y _ _ (show update r i v j ≠ 0 by rwa [update_of_ne ne]), mul_zero]⟩

/-- What the final records leave of the opposite kind, summed over them: `ad − bc`. -/
def opposite (L : List (Step R)) : ℝ := ∑ r, (sent L r).det

/-- **Each record gives one factor**, whatever the signal does in between and in whichever order the records are met. -/
theorem opposite_eq (L : List (Step R)) (ok : Twice L) : opposite L = size L * ∏ i, table i L 0 0 := by
  have one : ∀ r r' : R → Fin 2, ∏ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) (r i) (r' i) = if r = r' then 1 else 0 := fun r r' => by
    by_cases e : r = r'
    · subst e; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
      rw [if_neg e]; exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)
  have a : opposite L = reading (fun _ => 1) (run L (start 0)) (run L (start 1)) := by
    simp [opposite, reading, one, sent, Matrix.det_fin_two]
    exact sum_congr rfl fun r _ => by ring
  have bl : ∀ (i : R) (x : Fin 2), Blank i (start x) := fun i x s r hr => if_neg fun e => hr (by rw [e.2]; rfl)
  rw [a, reading_run L ok _ _ fun i _ => ⟨bl i 0, bl i 1⟩]
  congr 1
  rw [reading, sum_eq_single 0, sum_eq_single 0]
  · simp [start]
  · intro r _ hr; simp [start, hr]
  · simp
  · intro r _ hr; exact sum_eq_zero fun r' _ => by simp [start, hr]
  · simp

/-- The steps of one record. -/
def own (i : R) : List (Step R) → List (Step R)
  | [] => []
  | .turn _ _ :: L => own i L
  | .meet j :: L => if j = i then .meet i :: own i L else own i L
  | .spin j p q :: L => if j = i then .spin i p q :: own i L else own i L

omit [Fintype R] in
theorem own_met (i : R) (L : List (Step R)) : met i (own i L) = met i L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp only [own, met] <;> (try split_ifs) <;> simp_all [met]

omit [Fintype R] in
theorem own_table (i : R) (L : List (Step R)) : table i (own i L) = table i L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp only [own, table] <;> (try split_ifs) <;> simp_all [table, own_met]

omit [Fintype R] in
/-- **A record that is met once lets nothing of the opposite kind through.** -/
theorem factor_once {i : R} {L : List (Step R)} (h : own i L = [.meet i]) : table i L 0 0 = 0 := by
  rw [← own_table, h]; simp [table, met, Matrix.mul_apply, Fin.sum_univ_two]

omit [Fintype R] in
/-- **A record that is met twice, with the turn `(p, q)` in between, lets `p² − q²` through**: the cosine of twice the turn, times its size. -/
theorem factor_twice {i : R} {L : List (Step R)} {p q : ℝ} (h : own i L = [.meet i, .spin i p q, .meet i]) : table i L 0 0 = p ^ 2 - q ^ 2 := by
  rw [← own_table, h]; simp [table, met, turnBy, Matrix.mul_apply, Fin.sum_univ_two]; ring

omit [Fintype R] in
theorem factor_none {i : R} {L : List (Step R)} (h : own i L = []) : table i L 0 0 = 1 := by
  rw [← own_table, h]; simp [table]

end Distinctions.RecordReuse
