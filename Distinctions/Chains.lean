import CliffordMachine.ThreeOutcomes
import Distinctions.Closing
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# The squared rule from chains of triangles

`Closing.lean` leaves one thing assumed about graphs: that relations are tables of pairs. Here a graph **without loops** (`Tree`) is built from `+`, `×` and ports that hold
a value, joined one port at a time. Joined relations hold together when some value at the shared port fits both. That is all.

* **Then every relation is a table** (`tree_table`): a number linear in the pair at each open port, which reads `0` exactly where the relation holds. So with one open port
  it settles one value, or it holds everywhere (`one_value`).
* **A loop is where this stops** (`loop_no_table`): `y × y = x` holds for the values `x` that are squares, and no table reads `0` exactly there.

**The squared rule needs no loop** (`squared_rule_of_chains`). The outcomes of the three-outcome questions are chains (`first`, `second`, `third`), and joining them to a shared
port closes nothing. So the rule can be said and proved with plain values. What is assumed is about the far end of a port, once the near end is part of a tree:

* `never`, `one`, `nonneg`: a value the relation settles never occurs, and exactly one of a value and its opposite does;
* `names`: renaming the values, so that opposites stay opposites, changes no odds;
* `Asks`: the three outcomes occur with *some* frequencies, and the far end gives what it gives when nothing is asked.

No table, no pair turned into minus itself, no sum over routes and no sum of squares is among them. `p² + q²` comes from what is opposite to what (`keeps_iff`).
The squared rule meets them all (`born_odds`, `born_asks`).

Two prices. Ports hold real numbers, not only fractions, since `k` in `t = k` has to reach every angle. And that these three outcomes make up *one* question is assumed here.
`TwoAnswers.lean` derives it from two questions with two answers each. `Joint.lean`
explains it with loops (they exclude each other) and by adding tables (they are all there is).
-/

namespace Distinctions.Chains

open Matrix Real Distinctions.Joining

/-! ## Graphs without loops -/

/-- The ports of one triangle: two small ones, `none` and `some none`, and the big one. -/
abbrev Three := Option (Option Unit)

/-- A graph of `+` and `×` without loops, by its open ports. -/
inductive Tree (F : Type) [Field F] : Type → Type 1
  | plus : Tree F Three
  | times : Tree F Three
  /-- A port that holds a value. -/
  | holds (w : Fin 2 → F) (h : w ≠ 0) : Tree F Unit
  /-- Join two graphs at one port. -/
  | join {ι κ : Type} (A : Tree F (Option ι)) (B : Tree F (Option κ)) : Tree F (ι ⊕ κ)
  /-- Call the ports something else. -/
  | name {ι κ : Type} (e : ι ≃ κ) (A : Tree F ι) : Tree F κ

variable {F : Type} [Field F]

/-- One value at the joined port, the others as given. -/
def at_ {ι : Type} (y : Fin 2 → F) (x : ι → Fin 2 → F) : Option ι → Fin 2 → F := fun o => o.elim y x

/-- The relation holds. For `+` and `×` this is `a + b = c` and `a × b = c` without dividing; joined graphs hold when some value at the shared port fits both. -/
def Tree.fits : {ι : Type} → Tree F ι → (ι → Fin 2 → F) → Prop
  | _, .plus, x => x none 0 * x (some none) 1 * x (some (some ())) 1 + x none 1 * x (some none) 0 * x (some (some ())) 1 -
      x none 1 * x (some none) 1 * x (some (some ())) 0 = 0
  | _, .times, x => x none 0 * x (some none) 0 * x (some (some ())) 1 - x none 1 * x (some none) 1 * x (some (some ())) 0 = 0
  | _, .holds w _, x => w 0 * x () 1 - w 1 * x () 0 = 0
  | _, .join A B, x => ∃ y : Fin 2 → F, y ≠ 0 ∧ A.fits (at_ y (x ∘ Sum.inl)) ∧ B.fits (at_ y (x ∘ Sum.inr))
  | _, .name e A, x => A.fits (x ∘ e)

/-- With plain numbers in the ports they are what they are called. -/
theorem plus_plain (a b c : F) : (Tree.plus : Tree F Three).fits (at_ ![a, 1] (at_ ![b, 1] fun _ => ![c, 1])) ↔ a + b = c := by
  simp [Tree.fits, at_, sub_eq_zero]

theorem times_plain (a b c : F) : (Tree.times : Tree F Three).fits (at_ ![a, 1] (at_ ![b, 1] fun _ => ![c, 1])) ↔ a * b = c := by
  simp [Tree.fits, at_, sub_eq_zero]

/-! ## They are tables -/

section
open Classical in
/-- Fix the value at one port. -/
noncomputable def fixed {ι : Type} (T : MultilinearMap F (fun _ : Option ι => Fin 2 → F) F) (y : Fin 2 → F) : MultilinearMap F (fun _ : ι => Fin 2 → F) F :=
  MultilinearMap.mk' (fun x => T (at_ y x))
    (fun m i a b => by
      have u : ∀ c, at_ y (Function.update m i c) = Function.update (at_ y m) (some i) c := fun c => by
        funext o; cases o with
        | none => simp [at_]
        | some j => by_cases h : j = i <;> simp [at_, h]
      rw [u, u, u, T.map_update_add])
    (fun m i c a => by
      have u : ∀ c, at_ y (Function.update m i c) = Function.update (at_ y m) (some i) c := fun c => by
        funext o; cases o with
        | none => simp [at_]
        | some j => by_cases h : j = i <;> simp [at_, h]
      rw [u, u, T.map_update_smul])

theorem fixed_apply {ι : Type} (T : MultilinearMap F (fun _ : Option ι => Fin 2 → F) F) (y : Fin 2 → F) (x : ι → Fin 2 → F) : fixed T y x = T (at_ y x) := rfl

/-- A table is linear in the pair at the joined port. -/
theorem split {ι : Type} (T : MultilinearMap F (fun _ : Option ι => Fin 2 → F) F) (y : Fin 2 → F) (x : ι → Fin 2 → F) :
    T (at_ y x) = y 0 * T (at_ ![1, 0] x) + y 1 * T (at_ ![0, 1] x) := by
  classical
  have u : ∀ c, at_ c x = Function.update (at_ (0 : Fin 2 → F) x) none c := fun c => by
    funext o; cases o <;> simp [at_]
  have e : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  conv_lhs => rw [e, u, T.map_update_add, T.map_update_smul, T.map_update_smul, ← u, ← u]
  simp

/-- Two tables on separate ports, multiplied. -/
noncomputable def mult {ι κ : Type} (S : MultilinearMap F (fun _ : ι => Fin 2 → F) F) (T : MultilinearMap F (fun _ : κ => Fin 2 → F) F) :
    MultilinearMap F (fun _ : ι ⊕ κ => Fin 2 → F) F := (LinearMap.mul' F F).compMultilinearMap (S.domCoprod T)

theorem mult_apply {ι κ : Type} (S : MultilinearMap F (fun _ : ι => Fin 2 → F) F) (T : MultilinearMap F (fun _ : κ => Fin 2 → F) F) (x : ι ⊕ κ → Fin 2 → F) :
    mult S T x = S (x ∘ Sum.inl) * T (x ∘ Sum.inr) := by
  simp [mult, MultilinearMap.domCoprod_apply, Function.comp_def]

/-- One entry from each port, multiplied. -/
noncomputable def entry {ι : Type} [Fintype ι] (f : ι → Fin 2) : MultilinearMap F (fun _ : ι => Fin 2 → F) F :=
  (MultilinearMap.mkPiAlgebra F ι F).compLinearMap fun i => LinearMap.proj (f i)

theorem entry_apply {ι : Type} [Fintype ι] (f : ι → Fin 2) (x : ι → Fin 2 → F) : entry f x = ∏ i, x i (f i) := by simp [entry]
end

/-- **A graph of `+` and `×` without loops is a table.** Only "some value fits" is used where triangles meet. -/
theorem tree_table {ι : Type} (t : Tree F ι) : ∃ T : MultilinearMap F (fun _ : ι => Fin 2 → F) F, ∀ x, t.fits x ↔ T x = 0 := by
  induction t with
  | plus =>
    refine ⟨entry (fun o => o.elim 0 fun _ => 1) + entry (fun o => o.elim 1 fun p => p.elim 0 fun _ => 1) - entry (fun o => o.elim 1 fun p => p.elim 1 fun _ => 0), fun x => ?_⟩
    simp [Tree.fits, entry_apply, Fintype.prod_option, mul_assoc]
  | times =>
    refine ⟨entry (fun o => o.elim 0 fun p => p.elim 0 fun _ => 1) - entry (fun o => o.elim 1 fun p => p.elim 1 fun _ => 0), fun x => ?_⟩
    simp [Tree.fits, entry_apply, Fintype.prod_option, mul_assoc]
  | holds w h =>
    refine ⟨w 0 • entry (fun _ => 1) - w 1 • entry (fun _ => 0), fun x => ?_⟩
    simp [Tree.fits, entry_apply]
  | join A B hA hB =>
    obtain ⟨S, hS⟩ := hA
    obtain ⟨T, hT⟩ := hB
    refine ⟨mult (fixed S ![1, 0]) (fixed T ![0, 1]) - mult (fixed S ![0, 1]) (fixed T ![1, 0]), fun x => ?_⟩
    have := fits_pair ![S (at_ ![1, 0] (x ∘ Sum.inl)), S (at_ ![0, 1] (x ∘ Sum.inl))] ![T (at_ ![1, 0] (x ∘ Sum.inr)), T (at_ ![0, 1] (x ∘ Sum.inr))]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [_root_.sub_apply, mult_apply, mult_apply, fixed_apply, fixed_apply, fixed_apply, fixed_apply, ← this]
    simp only [Tree.fits, hS, hT]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [split S y, split T y, mul_comm (y 0) (S _), mul_comm (y 1) (S _)]
  | name e A hA =>
    obtain ⟨S, hS⟩ := hA
    exact ⟨S.domDomCongr e, fun x => by simp only [Tree.fits, hS]; rfl⟩

/-- The two pairs are one value. -/
def Same (w v : Fin 2 → F) : Prop := w 0 * v 1 - w 1 * v 0 = 0

/-- What a graph with one open port says about the value there. -/
def Tree.says (t : Tree F Unit) (v : Fin 2 → F) : Prop := t.fits fun _ => v

/-- **With one open port, a graph without loops settles one value or holds everywhere.** -/
theorem one_value (t : Tree F Unit) (h : ∃ v, ¬ t.says v) : ∃ w : Fin 2 → F, w ≠ 0 ∧ ∀ v, t.says v ↔ Same w v := by
  obtain ⟨T, hT⟩ := tree_table t
  have s : ∀ v : Fin 2 → F, T (fun _ => v) = v 0 * T (fun _ => ![1, 0]) + v 1 * T (fun _ => ![0, 1]) := fun v => by
    classical
    have u : ∀ c : Fin 2 → F, (fun _ : Unit => c) = Function.update (fun _ => 0) () c := fun c => by funext i; simp
    have e : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e, u, T.map_update_add, T.map_update_smul, T.map_update_smul, ← u, ← u]
    simp
  refine ⟨![T (fun _ => ![0, 1]), -T (fun _ => ![1, 0])], fun e => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ := h
    have a := congrFun e 0
    have b := congrFun e 1
    simp at a b
    exact hv ((hT _).2 (by rw [s, a, b]; ring))
  · rw [Tree.says, hT, s, Same]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linear_combination h

/-- **A loop need not be a table.** Close two ports of `×` on each other, `y × y = x`: no table reads `0` exactly at the values that fit. -/
theorem loop_no_table : ¬ ∃ T : MultilinearMap ℝ (fun _ : Unit => Fin 2 → ℝ) ℝ, ∀ x : Fin 2 → ℝ, x ≠ 0 →
    ((∃ y : Fin 2 → ℝ, y ≠ 0 ∧ (Tree.times : Tree ℝ Three).fits (at_ y (at_ y fun _ => x))) ↔ T (fun _ => x) = 0) := by
  rintro ⟨T, hT⟩
  have s : ∀ v : Fin 2 → ℝ, T (fun _ => v) = v 0 * T (fun _ => ![1, 0]) + v 1 * T (fun _ => ![0, 1]) := fun v => by
    classical
    have u : ∀ c : Fin 2 → ℝ, (fun _ : Unit => c) = Function.update (fun _ => 0) () c := fun c => by funext i; simp
    have e : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_lhs => rw [e, u, T.map_update_add, T.map_update_smul, T.map_update_smul, ← u, ← u]
    simp
  have ne : ∀ a : ℝ, (![a, 1] : Fin 2 → ℝ) ≠ 0 := fun a e => by simpa using congrFun e 1
  have a := (hT _ (ne 1)).1 ⟨![1, 1], ne 1, by simp [Tree.fits, at_]⟩
  have b := (hT _ (ne 4)).1 ⟨![2, 1], ne 2, by simp [Tree.fits, at_]; norm_num⟩
  rw [s] at a b
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b
  obtain ⟨y, y0, h⟩ := (hT _ (ne (-1))).2 (by rw [s]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  simp [Tree.fits, at_] at h
  apply y0
  ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1)]

/-! ## The three outcomes, as chains -/

/-- One port, and one port beside none. -/
def lone : Unit ≃ Option Empty := ⟨fun _ => none, fun _ => (), fun _ => rfl, fun o => by rcases o with _ | ⟨⟨⟩⟩; rfl⟩

/-- Put a graph with one open port into the first port of another. -/
def feed {ι : Type} (T : Tree F (Option ι)) (A : Tree F Unit) : Tree F ι :=
  .name (Equiv.sumEmpty ι Empty) (.join T (.name lone A))

theorem feed_fits {ι : Type} (T : Tree F (Option ι)) (A : Tree F Unit) (x : ι → Fin 2 → F) :
    (feed T A).fits x ↔ ∃ y : Fin 2 → F, y ≠ 0 ∧ T.fits (at_ y x) ∧ A.says y := by
  have e : ∀ y : Fin 2 → F, (at_ y ((x ∘ Equiv.sumEmpty ι Empty) ∘ Sum.inr)) ∘ lone = fun _ => y := fun y => by
    funext u; rfl
  have l : (x ∘ Equiv.sumEmpty ι Empty) ∘ Sum.inl = x := by funext i; simp
  simp only [feed, Tree.fits, e, l, Tree.says]

/-- A graph that settles a plain number. -/
def Settles (A : Tree F Unit) (a : F) : Prop := ∀ v, A.says v ↔ Same ![a, 1] v

theorem feed_settled {ι : Type} {T : Tree F (Option ι)} {A : Tree F Unit} {a : F} (h : Settles A a) (x : ι → Fin 2 → F)
    (scale : ∀ (l : F) (y : Fin 2 → F), l ≠ 0 → (T.fits (at_ (l • y) x) ↔ T.fits (at_ y x))) : (feed T A).fits x ↔ T.fits (at_ ![a, 1] x) := by
  rw [feed_fits]
  constructor
  · rintro ⟨y, y0, hT, hA⟩
    have s := (h y).1 hA
    simp [Same] at s
    have y1 : y 1 ≠ 0 := fun e => y0 (by ext i; fin_cases i <;> simp [e]; simpa [e] using s)
    have : y = y 1 • ![a, 1] := by ext i; fin_cases i <;> simp; linear_combination -s
    rw [this] at hT
    exact (scale _ _ y1).1 hT
  · intro hT
    exact ⟨![a, 1], fun e => by simpa using congrFun e 1, hT, (h _).2 (by simp [Same])⟩

/-- Exchange the first small port and the big one. -/
def turned (T : Tree F Three) : Tree F Three := .name (Equiv.swap none (some (some ()))) T

/-- The number `a`. -/
def num (a : F) : Tree F Unit := .holds ![a, 1] fun e => by simpa using congrFun e 1

theorem num_settles (a : F) : Settles (num a) a := fun v => by simp [Tree.says, Tree.fits, num, Same]

/-- `A + B`, `C − B`, `A × B` and `C ÷ B`: a triangle with two ports filled. -/
def add (A B : Tree F Unit) : Tree F Unit := feed (feed .plus A) B
def sub (C B : Tree F Unit) : Tree F Unit := feed (feed (turned .plus) C) B
def mul (A B : Tree F Unit) : Tree F Unit := feed (feed .times A) B
def div (C B : Tree F Unit) : Tree F Unit := feed (feed (turned .times) C) B

/-- The three triangles' readings are unchanged in truth when the pair at a port is resized. -/
theorem resize {l r r' : F} (hl : l ≠ 0) (h : r' = l * r) : r' = 0 ↔ r = 0 := by rw [h, mul_eq_zero]; exact or_iff_right hl

omit [Field F] in
theorem swap_at (x y z : Fin 2 → F) : (at_ x (at_ y fun _ : Unit => z)) ∘ (Equiv.swap none (some (some ()))) = at_ z (at_ y fun _ => x) := by
  funext o
  rcases o with _ | _ | _
  · simp [at_]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
  · simp [at_]

/-- Both ports filled with plain numbers. -/
theorem two_settled {T : Tree F Three} {A B : Tree F Unit} {a b : F} (hA : Settles A a) (hB : Settles B b)
    (r : (Fin 2 → F) → (Fin 2 → F) → (Fin 2 → F) → F) (hr : ∀ x y z, T.fits (at_ x (at_ y fun _ => z)) ↔ r x y z = 0)
    (h1 : ∀ l x y z, r (l • x) y z = l * r x y z) (h2 : ∀ l x y z, r x (l • y) z = l * r x y z) (z : Fin 2 → F) :
    (feed (feed T A) B).says z ↔ r ![a, 1] ![b, 1] z = 0 := by
  have inner : ∀ y, (feed T A).fits (at_ y fun _ => z) ↔ r ![a, 1] y z = 0 := fun y => by
    rw [feed_settled hA _ (fun l x hl => by rw [hr, hr]; exact resize hl (h1 l x y z)), hr]
  rw [Tree.says, feed_settled hB _ (fun l y hl => by rw [inner, inner]; exact resize hl (h2 l _ y z)), inner]

theorem add_settles {A B : Tree F Unit} {a b : F} (hA : Settles A a) (hB : Settles B b) : Settles (add A B) (a + b) := fun z => by
  rw [add, two_settled hA hB (fun x y z => x 0 * y 1 * z 1 + x 1 * y 0 * z 1 - x 1 * y 1 * z 0) (fun x y z => by simp [Tree.fits, at_])
    (by intros; simp; ring) (by intros; simp; ring)]
  simp [Same]; constructor <;> intro h <;> linear_combination h

theorem sub_settles {C B : Tree F Unit} {c b : F} (hC : Settles C c) (hB : Settles B b) : Settles (sub C B) (c - b) := fun z => by
  rw [sub, two_settled hC hB (fun x y z => z 0 * y 1 * x 1 + z 1 * y 0 * x 1 - z 1 * y 1 * x 0)
    (fun x y z => by simp only [turned, Tree.fits, swap_at]; simp [at_]) (by intros; simp; ring) (by intros; simp; ring)]
  simp [Same]; constructor <;> intro h <;> linear_combination -h

theorem mul_settles {A B : Tree F Unit} {a b : F} (hA : Settles A a) (hB : Settles B b) : Settles (mul A B) (a * b) := fun z => by
  rw [mul, two_settled hA hB (fun x y z => x 0 * y 0 * z 1 - x 1 * y 1 * z 0) (fun x y z => by simp [Tree.fits, at_])
    (by intros; simp; ring) (by intros; simp; ring)]
  simp [Same]

theorem div_settles {C B : Tree F Unit} {c b : F} (hC : Settles C c) (hB : Settles B b) (b0 : b ≠ 0) : Settles (div C B) (c / b) := fun z => by
  rw [div, two_settled hC hB (fun x y z => z 0 * y 0 * x 1 - z 1 * y 1 * x 0)
    (fun x y z => by simp only [turned, Tree.fits, swap_at]; simp [at_]) (by intros; simp; ring) (by intros; simp; ring)]
  simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h
  · field_simp; linear_combination -h
  · field_simp at h; linear_combination -h

/-- Outcome 1 at the far end: a plain value. -/
noncomputable def first : Tree ℝ Unit := num 0

/-- Outcome 2 at the far end: `t × k = τ`, `v + 1 = τ`, `v × w = 2`, `w + 1 = x`, where the port `t` holds `k` and `x` is the shared port. -/
noncomputable def second (k : ℝ) : Tree ℝ Unit := add (div (num 2) (sub (mul (num k) (num k)) (num 1))) (num 1)

/-- Outcome 3: the same with `−x`. -/
noncomputable def third (k : ℝ) : Tree ℝ Unit := mul (second k) (num (-1))

theorem second_settles {k : ℝ} (hk : 1 < k) : Settles (second k) ((k ^ 2 + 1) / (k ^ 2 - 1)) := by
  have d : k * k - 1 ≠ 0 := by nlinarith
  have h := add_settles (div_settles (num_settles 2) (sub_settles (mul_settles (num_settles k) (num_settles k)) (num_settles 1)) d) (num_settles 1)
  have e : 2 / (k * k - 1) + 1 = (k ^ 2 + 1) / (k ^ 2 - 1) := by
    have d' : k ^ 2 - 1 ≠ 0 := by rw [pow_two]; exact d
    field_simp; ring
  rwa [e] at h

theorem third_settles {k : ℝ} (hk : 1 < k) : Settles (third k) (-((k ^ 2 + 1) / (k ^ 2 - 1))) := by
  have h := mul_settles (second_settles hk) (num_settles (-1))
  rwa [mul_neg_one] at h

/-! ## What is assumed -/

/-- The other answer: the opposite of `p/q` is `−q/p`. -/
def opp (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![-u 1, u 0]

/-- A renaming of the values under which opposites stay opposites. -/
def Keeps (S : Matrix (Fin 2) (Fin 2) ℝ) : Prop := S.det ≠ 0 ∧ ∀ u, Same (opp (S *ᵥ u)) (S *ᵥ opp u)

/-- `D R v` is how often the far end gives `v` when `R` is what the graph says there, and `A v` how often when nothing is asked. -/
structure Odds (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) : Prop where
  nonneg : ∀ (t : Tree ℝ Unit) v, (∃ u, ¬ t.says u) → v ≠ 0 → 0 ≤ D t.says v
  /-- Exactly one of the two answers occurs. -/
  one : ∀ (t : Tree ℝ Unit) v, (∃ u, ¬ t.says u) → v ≠ 0 → D t.says v + D t.says (opp v) = 1
  /-- What the graph settles never occurs at the far end. -/
  never : ∀ (t : Tree ℝ Unit) v, (∃ u, ¬ t.says u) → v ≠ 0 → t.says v → D t.says v = 0
  /-- Names are not facts, as long as opposites stay opposites. -/
  names : ∀ (t t' : Tree ℝ Unit) S v, (∃ u, ¬ t.says u) → Keeps S → (∀ x, t'.says (S *ᵥ x) ↔ t.says x) → v ≠ 0 → D t'.says (S *ᵥ v) = D t.says v
  one_alone : ∀ v, v ≠ 0 → A v + A (opp v) = 1
  names_alone : ∀ S v, Keeps S → v ≠ 0 → A (S *ᵥ v) = A v

/-- **The three outcomes occur with some frequencies, and send no message.** -/
def Asks (D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) → ℝ) : Prop := ∀ k : ℝ, 1 < k → ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧
  ∀ v, v ≠ 0 → t₁ * D first.says v + t₂ * D (second k).says v + t₃ * D (third k).says v = A v

/-- **What keeps opposites opposite is a turn or a mirror, up to size.** Squares are not put in. -/
theorem keeps_iff (S : Matrix (Fin 2) (Fin 2) ℝ) : Keeps S ↔ ∃ z : ℝ, z ≠ 0 ∧ Sᵀ * S = z • 1 := by
  constructor
  · rintro ⟨d, h⟩
    have a := h ![1, 0]
    have b := h ![1, 1]
    simp [Same, opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b
    have o : S 0 0 * S 0 1 + S 1 0 * S 1 1 = 0 := by linear_combination -a
    have q : S 0 0 ^ 2 + S 1 0 ^ 2 = S 0 1 ^ 2 + S 1 1 ^ 2 := by linear_combination b
    refine ⟨S 0 0 ^ 2 + S 1 0 ^ 2, fun z => d ?_, ?_⟩
    · have x : S 0 0 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 1 0)]
      have y : S 1 0 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 1 0)]
      rw [Matrix.det_fin_two, x, y]; ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination o
      · linear_combination o
      · linear_combination -q
  · rintro ⟨z, hz, h⟩
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    refine ⟨fun d => hz ?_, fun u => ?_⟩
    · have := congrArg Matrix.det h
      rw [Matrix.det_mul, d, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
      simpa using this.symm
    · simp [Same, opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (u 0 * u 1) * h00 - (u 0 * u 1) * h11 + (u 1 ^ 2 - u 0 ^ 2) * h01

/-! ## The rule -/

/-- The value at an angle. -/
noncomputable def pt (x : ℝ) : Fin 2 → ℝ := ![cos (x / 2), sin (x / 2)]

theorem pt_ne (x : ℝ) : pt x ≠ 0 := fun e => by
  have a := congrFun e 0
  have b := congrFun e 1
  simp [pt] at a b
  have := sin_sq_add_cos_sq (x / 2)
  rw [a, b] at this; norm_num at this

theorem opp_pt (x : ℝ) : opp (pt x) = pt (x + π) := by
  ext i; fin_cases i <;> simp [opp, pt, add_div, cos_add_pi_div_two, sin_add_pi_div_two]

theorem exists_pt {v : Fin 2 → ℝ} (h : v ≠ 0) : ∃ r x : ℝ, r ≠ 0 ∧ v = r • pt x := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  refine ⟨‖z‖, 2 * Complex.arg z, fun e => h ?_, ?_⟩
  · have z0 := norm_eq_zero.1 e
    ext i; fin_cases i
    · simpa [hz] using congrArg Complex.re z0
    · simpa [hz] using congrArg Complex.im z0
  · ext i; fin_cases i
    · simp [pt, Complex.norm_mul_cos_arg, hz]
    · simp [pt, Complex.norm_mul_sin_arg, hz]

/-- `0` degrees: the value `1/0`. -/
noncomputable def start : Tree ℝ Unit := .holds (pt 0) (pt_ne 0)

theorem start_says (v : Fin 2 → ℝ) : start.says v ↔ v 1 = 0 := by simp [start, Tree.says, Tree.fits, pt]

theorem proper {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) : ∃ u, ¬ t.says u := by
  refine ⟨opp w, fun e => w0 ?_⟩
  have e := (h _).1 e
  simp [Same, opp] at e
  ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1)]

theorem keeps_smul {r : ℝ} (h : r ≠ 0) : Keeps (r • 1) := (keeps_iff _).2 ⟨r ^ 2, pow_ne_zero 2 h, by
  rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, one_mul, pow_two]⟩

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A)
include O

theorem half {v : Fin 2 → ℝ} (hv : v ≠ 0) : A v = 1 / 2 := by
  have := O.names_alone !![0, -1; 1, 0] v ((keeps_iff _).2 ⟨1, one_ne_zero, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩) hv
  have e : !![0, -1; 1, 0] *ᵥ v = opp v := by ext i; fin_cases i <;> simp [opp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e] at this
  linarith [O.one_alone v hv]

/-- The size of a pair does not matter. -/
theorem size_free {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) {r : ℝ} (hr : r ≠ 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D t.says (r • v) = D t.says v := by
  have := O.names t t (r • 1) v (proper w0 h) (keeps_smul hr) (fun x => by
    rw [h, h, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact resize hr (by simp; ring)) hv
  rwa [Matrix.smul_mulVec, Matrix.one_mulVec] at this

/-- Only the angle between the settled value and the one asked for matters. -/
theorem between {t : Tree ℝ Unit} {a : ℝ} (h : ∀ v, t.says v ↔ Same (pt a) v) (b : ℝ) : D t.says (pt b) = D start.says (pt (b - a)) := by
  have := O.names t start !![cos (a / 2), sin (a / 2); -sin (a / 2), cos (a / 2)] (pt b) (proper (pt_ne a) h) ((keeps_iff _).2 ⟨1, one_ne_zero, by
    have := sin_sq_add_cos_sq (a / 2)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩) (fun x => by
    rw [start_says, h]
    simp [Same, pt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor <;> intro e <;> linear_combination e) (pt_ne b)
  rw [← this]
  congr 1
  ext i; fin_cases i <;> simp [pt, sub_div, cos_sub, sin_sub, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem corr_eq (H : Asks D A) (x : ℝ) : 1 - 2 * D start.says (pt x) = cos x := by
  have st : ∀ v, start.says v ↔ Same (pt 0) v := fun v => Iff.rfl
  have pr := proper (pt_ne 0) st
  set E : ℝ → ℝ := fun x => 1 - 2 * D start.says (pt x) with hE
  have per : ∀ x, E (x + 2 * π) = E x := fun x => by
    have e : pt (x + 2 * π) = (-1 : ℝ) • pt x := by
      ext i; fin_cases i <;> simp [pt, show (x + 2 * π) / 2 = x / 2 + π by ring, cos_add_pi, sin_add_pi]
    simp only [hE]; rw [e, size_free O (pt_ne 0) st (by norm_num) (pt_ne x)]
  have ev : ∀ x, E (-x) = E x := fun x => by
    have := O.names start start !![1, 0; 0, -1] (pt x) pr ((keeps_iff _).2 ⟨1, one_ne_zero, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩) (fun y => by
      rw [start_says, start_says]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]) (pt_ne x)
    have e : !![1, 0; 0, -1] *ᵥ pt x = pt (-x) := by
      ext i; fin_cases i <;> simp [pt, neg_div, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [e] at this
    simp only [hE, this]
  have z : E 0 = 1 := by simp only [hE]; rw [O.never start (pt 0) pr (pt_ne 0) ((start_says _).2 (by simp [pt]))]; ring
  have hopp : ∀ x, E (x + π) = -E x := fun x => by
    have := O.one start (pt x) pr (pt_ne x)
    rw [opp_pt] at this
    simp only [hE]; linarith
  -- a question that has only two outcomes left
  have two : ∀ φ, (∀ β, E (β - φ) = -E (β + φ)) → CliffordMachine.ThreeOutcomes.KeepsEven E φ := fun φ h =>
    ⟨0, 1 / 2, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, fun β => by rw [h]; ring⟩
  refine CliffordMachine.ThreeOutcomes.rule_of_outcomes ev per z (fun c s φ hc hcs h1 h2 => ?_) x
  have cd : (1 : ℝ) + c ^ 2 ≠ 0 := by positivity
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  rcases hc.eq_or_lt with rfl | c0
  · -- the outcomes are opposite to each other
    have hc' : cos φ = -1 := by rw [h1, hs]; norm_num
    refine ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, fun β => ?_⟩
    obtain ⟨n, hn⟩ := (Real.cos_eq_neg_one_iff).1 hc'
    have pz : Function.Periodic E (2 * π) := per
    have : E (β - φ) = -E β := by
      rw [← hn, show β - (π + n * (2 * π)) = (β - π) - n * (2 * π) by ring, pz.sub_int_mul_eq, ← neg_eq_iff_eq_neg, ← hopp, sub_add_cancel]
    rw [this]; ring
  have cle : c ≤ 1 := by nlinarith [sq_nonneg s]
  rcases cle.eq_or_lt with rfl | c1
  · have hc' : cos φ = 0 := by rw [h1, hs]; norm_num
    have hs' : sin φ = 1 := by rw [h2]; norm_num
    refine two φ fun β => ?_
    obtain ⟨n, hn⟩ := (Real.sin_eq_one_iff).1 hs'
    have pz : Function.Periodic E (2 * π) := per
    have e1 : E (β - φ) = E (β - π / 2) := by
      rw [← hn, show β - (π / 2 + n * (2 * π)) = (β - π / 2) - n * (2 * π) by ring, pz.sub_int_mul_eq]
    have e2 : E (β + φ) = E (β + π / 2) := by
      rw [← hn, show β + (π / 2 + n * (2 * π)) = (β + π / 2) + n * (2 * π) by ring, pz.int_mul n]
    rw [e1, e2, show β + π / 2 = (β - π / 2) + π by ring, hopp, neg_neg]
  -- the chain with `k` in its port
  have q0 : 0 < (1 + c) / (1 - c) := div_pos (by linarith) (by linarith)
  set k := √((1 + c) / (1 - c)) with hk
  have k2 : k ^ 2 = (1 + c) / (1 - c) := sq_sqrt q0.le
  have k1 : 1 < k := by
    rw [hk, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by linarith)]; linarith
  have y : (k ^ 2 + 1) / (k ^ 2 - 1) = 1 / c := by
    have : (1 : ℝ) - c ≠ 0 := by linarith
    have a : k ^ 2 + 1 = 2 / (1 - c) := by rw [k2]; field_simp; ring
    have b : k ^ 2 - 1 = 2 * c / (1 - c) := by rw [k2]; field_simp; ring
    rw [a, b]; field_simp
  -- its value is at the angle `π − φ`
  have dc : cos φ = 2 * cos (φ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have ds : sin φ = 2 * sin (φ / 2) * cos (φ / 2) := by rw [← sin_two_mul]; congr 1; ring
  have C2 : cos (φ / 2) ^ 2 * (1 + c ^ 2) = c ^ 2 := by
    rw [h1, hs] at dc; field_simp at dc; linear_combination -dc / 2
  have SC : sin (φ / 2) * cos (φ / 2) * (1 + c ^ 2) = c := by
    rw [h2] at ds; field_simp at ds; linear_combination -ds
  have C0 : cos (φ / 2) ≠ 0 := fun e => by rw [e] at C2; nlinarith [pow_pos c0 2]
  have tan : c * sin (φ / 2) = cos (φ / 2) := by
    have : cos (φ / 2) * (1 + c ^ 2) * (c * sin (φ / 2) - cos (φ / 2)) = 0 := by linear_combination c * SC - C2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero C0 cd)
    · linarith
  have c0' := c0.ne'
  have S0 : sin (φ / 2) ≠ 0 := fun e => C0 (by rw [← tan, e, mul_zero])
  have a1 : ∀ v, first.says v ↔ Same (pt π) v := fun v => by
    rw [first, num_settles 0 v]; simp [Same, pt]
  have p2 : pt (π - φ) = ![sin (φ / 2), cos (φ / 2)] := by
    ext i; fin_cases i <;> simp [pt, sub_div, cos_pi_div_two_sub, sin_pi_div_two_sub]
  have p3 : pt (φ - π) = ![sin (φ / 2), -cos (φ / 2)] := by
    ext i; fin_cases i <;> simp [pt, sub_div, cos_sub_pi_div_two, sin_sub_pi_div_two]
  have a2 : ∀ v, (second k).says v ↔ Same (pt (π - φ)) v := fun v => by
    rw [second_settles k1 v, y, p2]
    simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (resize (l := cos (φ / 2)) C0 ?_).symm
    field_simp; rw [← tan]; ring
  have a3 : ∀ v, (third k).says v ↔ Same (pt (φ - π)) v := fun v => by
    rw [third_settles k1 v, y, p3]
    simp only [Same, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (resize (l := -cos (φ / 2)) (neg_ne_zero.2 C0) ?_).symm
    field_simp; rw [← tan]; ring
  obtain ⟨t₁, t₂, t₃, q1, q2, q3, m⟩ := H k k1
  have sum : t₁ + t₂ + t₃ = 1 := by
    have a := m (pt 0) (pt_ne 0)
    have b := m (opp (pt 0)) (by rw [opp_pt]; exact pt_ne _)
    have o1 := O.one first (pt 0) (proper (pt_ne _) a1) (pt_ne 0)
    have o2 := O.one (second k) (pt 0) (proper (pt_ne _) a2) (pt_ne 0)
    have o3 := O.one (third k) (pt 0) (proper (pt_ne _) a3) (pt_ne 0)
    have oA := O.one_alone (pt 0) (pt_ne 0)
    linear_combination a + b + oA - t₁ * o1 - t₂ * o2 - t₃ * o3
  refine ⟨t₁, t₃, t₂, q1, q3, q2, by linarith, fun β => ?_⟩
  have g := m (pt (β + π)) (pt_ne _)
  rw [half O (pt_ne _), between O a1, between O a2, between O a3, show β + π - π = β by ring, show β + π - (π - φ) = β + φ by ring,
    show β + π - (φ - π) = (β - φ) + 2 * π by ring] at g
  have pe := per (β - φ)
  simp only [hE] at pe ⊢
  linear_combination sum - 2 * g - t₃ * pe

/-- **The squared rule, from chains of triangles and plain values.** If the graph settles `w` at the far end of a port, the far end gives `v` as often as the square of
`p s − q r`, as a share of `(p² + q²) (r² + s²)`. -/
theorem squared_rule_of_chains (H : Asks D A) {t : Tree ℝ Unit} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, t.says v ↔ Same w v) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
  obtain ⟨r, a, hr, rfl⟩ := exists_pt w0
  obtain ⟨l, b, hl, rfl⟩ := exists_pt hv
  have h' : ∀ v, t.says v ↔ Same (pt a) v := fun v => by rw [h]; exact resize hr (by simp; ring)
  rw [size_free O (pt_ne a) h' hl (pt_ne b), between O h' b]
  have e := corr_eq O H (b - a)
  have e2 : cos (b - a) = 1 - 2 * sin (b / 2 - a / 2) ^ 2 := by
    rw [show b - a = 2 * (b / 2 - a / 2) by ring, cos_two_mul]; linear_combination 2 * sin_sq_add_cos_sq (b / 2 - a / 2)
  have g : D start.says (pt (b - a)) = sin (b / 2 - a / 2) ^ 2 := by linarith
  have na : ∀ x r : ℝ, (r • pt x) 0 ^ 2 + (r • pt x) 1 ^ 2 = r ^ 2 := fun x r => by simp [pt]; linear_combination r ^ 2 * sin_sq_add_cos_sq (x / 2)
  rw [g, na, na, sin_sub]
  simp [pt]; field_simp

/-- For every graph without loops that says anything about the far end. -/
theorem squared_rule_of_tree (H : Asks D A) (t : Tree ℝ Unit) (h : ∃ u, ¬ t.says u) : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ (∀ v, t.says v ↔ Same w v) ∧
    ∀ v, v ≠ 0 → D t.says v = (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) := by
  obtain ⟨w, w0, hw⟩ := one_value t h
  exact ⟨w, w0, hw, fun v hv => squared_rule_of_chains O H w0 hw hv⟩
end

/-! ## The assumptions do not contradict each other -/

/-- The share of squares. -/
noncomputable def share (w v : Fin 2 → ℝ) : ℝ := (w 0 * v 1 - w 1 * v 0) ^ 2 / ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2))

theorem sq_pos {w : Fin 2 → ℝ} (h : w ≠ 0) : 0 < w 0 ^ 2 + w 1 ^ 2 := by
  by_contra hc
  apply h
  ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

theorem share_smul {w v : Fin 2 → ℝ} {r : ℝ} (hr : r ≠ 0) : share (r • w) v = share w v := by
  simp only [share, Pi.smul_apply, smul_eq_mul]
  rw [show (r * w 0 * v 1 - r * w 1 * v 0) ^ 2 = r ^ 2 * (w 0 * v 1 - w 1 * v 0) ^ 2 by ring,
    show ((r * w 0) ^ 2 + (r * w 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = r ^ 2 * ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem same_smul {w w' : Fin 2 → ℝ} (h : w ≠ 0) (h' : w' ≠ 0) (s : Same w w') : ∃ r : ℝ, r ≠ 0 ∧ w' = r • w := by
  have p := sq_pos h
  have e : w' = ((w 0 * w' 0 + w 1 * w' 1) / (w 0 ^ 2 + w 1 ^ 2)) • w := by
    unfold Same at s
    ext i; fin_cases i <;> simp <;> field_simp
    · linear_combination -w 1 * s
    · linear_combination w 0 * s
  exact ⟨_, fun z => h' (by rw [e, z, zero_smul]), e⟩

open Classical in
/-- The squared rule, for what a graph says. -/
noncomputable def born (R : (Fin 2 → ℝ) → Prop) (v : Fin 2 → ℝ) : ℝ := if h : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ v, R v ↔ Same w v then share h.choose v else 0

theorem born_eq {R : (Fin 2 → ℝ) → Prop} {w : Fin 2 → ℝ} (w0 : w ≠ 0) (h : ∀ v, R v ↔ Same w v) (v : Fin 2 → ℝ) : born R v = share w v := by
  have ex : ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ ∀ v, R v ↔ Same w v := ⟨w, w0, h⟩
  rw [born, dif_pos ex]
  obtain ⟨c0, hc⟩ := ex.choose_spec
  obtain ⟨r, hr, e⟩ := same_smul w0 c0 ((h _).1 ((hc _).2 (by simp [Same]; ring)))
  rw [e, share_smul hr]

theorem share_opp {w v : Fin 2 → ℝ} (hw : w ≠ 0) (hv : v ≠ 0) : share w v + share w (opp v) = 1 := by
  have a := (sq_pos hw).ne'
  have b := (sq_pos hv).ne'
  have c : (opp v) 0 ^ 2 + (opp v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by simp [opp]; ring
  rw [share, share, c, ← add_div, div_eq_one_iff_eq (mul_ne_zero a b)]
  simp [opp]; ring

theorem share_step {S : Matrix (Fin 2) (Fin 2) ℝ} (h : Keeps S) (w v : Fin 2 → ℝ) : share (S *ᵥ w) (S *ᵥ v) = share w v := by
  obtain ⟨z, hz, e⟩ := (keeps_iff S).1 h
  have h00 := congrFun (congrFun e 0) 0
  have h01 := congrFun (congrFun e 0) 1
  have h11 := congrFun (congrFun e 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  have n : ∀ x, (S *ᵥ x) 0 ^ 2 + (S *ᵥ x) 1 ^ 2 = z * (x 0 ^ 2 + x 1 ^ 2) := fun x => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination x 0 ^ 2 * h00 + 2 * x 0 * x 1 * h01 + x 1 ^ 2 * h11
  have d : S.det ^ 2 = z ^ 2 := by
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at this
    simpa [pow_two] using this
  have r : ((S *ᵥ w) 0 * (S *ᵥ v) 1 - (S *ᵥ w) 1 * (S *ᵥ v) 0) = S.det * (w 0 * v 1 - w 1 * v 0) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring
  rw [share, share, n, n, r, mul_pow, d, show z * (w 0 ^ 2 + w 1 ^ 2) * (z * (v 0 ^ 2 + v 1 ^ 2)) = z ^ 2 * ((w 0 ^ 2 + w 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hz)]

theorem born_odds : Odds born fun _ => 1 / 2 where
  nonneg t v p hv := by
    obtain ⟨w, w0, h⟩ := one_value t p
    rw [born_eq w0 h]; unfold share; positivity
  one t v p hv := by
    obtain ⟨w, w0, h⟩ := one_value t p
    rw [born_eq w0 h, born_eq w0 h, share_opp w0 hv]
  never t v p hv s := by
    obtain ⟨w, w0, h⟩ := one_value t p
    have := (h v).1 s
    unfold Same at this
    rw [born_eq w0 h, share, this]; simp
  names t t' S v p k h hv := by
    obtain ⟨w, w0, hw⟩ := one_value t p
    have S0 : ∀ x : Fin 2 → ℝ, x ≠ 0 → S *ᵥ x ≠ 0 := fun x hx e => hx (Matrix.eq_zero_of_mulVec_eq_zero k.1 e)
    have p' : ∃ u, ¬ t'.says u := by
      obtain ⟨u, hu⟩ := p
      exact ⟨S *ᵥ u, fun e => hu ((h u).1 e)⟩
    obtain ⟨w', w0', hw'⟩ := one_value t' p'
    obtain ⟨r, hr, e⟩ := same_smul w0' (S0 w w0) ((hw' _).1 ((h w).2 ((hw w).2 (by simp [Same]; ring))))
    rw [born_eq w0' hw', born_eq w0 hw, ← share_step k w v, e, share_smul hr]
  one_alone := by intros; norm_num
  names_alone := by intros; rfl

theorem born_asks : Asks born fun _ => 1 / 2 := by
  intro k hk
  have n : ∀ a : ℝ, (![a, 1] : Fin 2 → ℝ) ≠ 0 := fun a e => by simpa using congrFun e 1
  have d : k ^ 2 - 1 ≠ 0 := by nlinarith
  have kp : 0 < k ^ 2 + 1 := by positivity
  set c := (k ^ 2 - 1) / (k ^ 2 + 1) with hc
  have c0 : c ≠ 0 := div_ne_zero d kp.ne'
  have c1 : c ^ 2 ≤ 1 := by rw [hc, div_pow, div_le_one (by positivity)]; nlinarith [sq_nonneg k]
  have y : (k ^ 2 + 1) / (k ^ 2 - 1) = 1 / c := by rw [hc, one_div_div]
  refine ⟨(1 - c ^ 2) / 2, (1 + c ^ 2) / 4, (1 + c ^ 2) / 4, by linarith, by positivity, by positivity, fun v hv => ?_⟩
  have b := (sq_pos hv).ne'
  rw [first, born_eq (n _) (num_settles 0), born_eq (n _) (second_settles hk), born_eq (n _) (third_settles hk), y]
  simp only [share, Matrix.cons_val_zero, Matrix.cons_val_one]
  have q : (1 : ℝ) + c ^ 2 ≠ 0 := by positivity
  have q1 : (1 / c) ^ 2 + 1 ^ 2 = (1 + c ^ 2) / c ^ 2 := by field_simp
  have q2 : (-(1 / c)) ^ 2 + 1 ^ 2 = (1 + c ^ 2) / c ^ 2 := by field_simp
  rw [q1, q2]
  field_simp
  ring

end Distinctions.Chains
