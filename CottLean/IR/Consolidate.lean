import CottLean.IR.Rewrite

/-!
# Consolidation

The first pass: combine atoms into known structure, using only the laws of `Consolidation`
(associativity, `+` commuting, integers commuting with everything and acting as scalars). Every rule
makes progress, since it shrinks the weight; none only reorders.

| rule | rewrite | law it uses |
|---|---|---|
| `unit` | `i ↦ C(0, 1)`, `j ↦ SD(0, 1)` | `0 + a = a`, `1·a = a` |
| `add` | `s + t ↦ s ⊕ t` | integer arithmetic; associativity and `+` commuting; integers as scalars |
| `mul` | `s · t ↦ s ⊗ t` | integer arithmetic; associativity; integers commuting |
| `add-assoc-left` | `(x + s) + t ↦ x + (s ⊕ t)` | associativity |
| `add-assoc-right` | `s + (t + x) ↦ (s ⊕ t) + x` | associativity |
| `add-comm-left` | `(s + x) + t ↦ x + (s ⊕ t)` | associativity, `+` commuting |
| `add-comm-right` | `s + (x + t) ↦ (s ⊕ t) + x` | associativity, `+` commuting |
| `mul-assoc-left` | `(x · s) · t ↦ x · (s ⊗ t)` | associativity |
| `mul-assoc-right` | `s · (t · x) ↦ (s ⊗ t) · x` | associativity |

`s` and `t` are consolidated leaves (integers, `C`, `SD`), `x` is any term, and `⊕`, `⊗` combine two
leaves where they can:

* `⊕`: integers add, an integer joins a `C` or `SD`'s real part, and two `C`s, or two `SD`s, add slot by
  slot. A `C` and an `SD` do not combine: that would need both units at once.
* `⊗`: integers multiply, and an integer scales a pure `im·i` or `hy·j`. A `C` with a real part is not
  scaled: `a·(r + m·i) = a·r + a·m·i` is distributivity, which this pass does not assume.

There is no commuting rule for `·`: `(s·x)·t` would need `x·t = t·x`, which holds only for integers.

## What is proved

* `consolidation_sound`: every rule keeps the value in every algebra with the consolidation laws, and
  so does every step, the loop, and every log the auditor accepts (`eval_consolidate`).
* `consolidation_shrinks`: every rule shrinks the weight, so the loop stops, and when it stops no rule
  applies anywhere (`consolidate_normal`).
-/

namespace Cott.IR

open Term

/-! ## Combining two leaves -/

/-- `s ⊕ t`, where two leaves combine under `+`. -/
def addLeaf : Term → Term → Option Term
  | int a, int b => some (int (a + b))
  | int a, c r m => some (c (a + r) m)
  | c r m, int a => some (c (r + a) m)
  | c r m, c r' m' => some (c (r + r') (m + m'))
  | int a, sd r h => some (sd (a + r) h)
  | sd r h, int a => some (sd (r + a) h)
  | sd r h, sd r' h' => some (sd (r + r') (h + h'))
  | _, _ => none

/-- `s ⊗ t`, where two leaves combine under `·`. -/
def mulLeaf : Term → Term → Option Term
  | int a, int b => some (int (a * b))
  | int a, c r m => if r = 0 then some (c 0 (a * m)) else none
  | c r m, int a => if r = 0 then some (c 0 (m * a)) else none
  | int a, sd r h => if r = 0 then some (sd 0 (a * h)) else none
  | sd r h, int a => if r = 0 then some (sd 0 (h * a)) else none
  | _, _ => none

theorem weight_addLeaf {s t u : Term} (h : addLeaf s t = some u) :
    u.weight = 1 ∧ 1 ≤ s.weight ∧ 1 ≤ t.weight := by
  refine ⟨?_, one_le_weight s, one_le_weight t⟩
  unfold addLeaf at h; split at h <;> (try simp at h) <;> (subst h; rfl)

theorem weight_mulLeaf {s t u : Term} (h : mulLeaf s t = some u) :
    u.weight = 1 ∧ 1 ≤ s.weight ∧ 1 ≤ t.weight := by
  refine ⟨?_, one_le_weight s, one_le_weight t⟩
  unfold mulLeaf at h; split at h <;> (try split_ifs at h) <;> (try simp at h) <;> (subst h; rfl)

section Laws

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)

instance : Std.Associative (α := R) (· + ·) := ⟨Consolidation.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨Consolidation.add_comm⟩

/-- Joining a `re + coef·u` leaf: the real parts add, the scaled units add as scalars. -/
private theorem leaf_add (r m r' m' : ℤ) (u : R) :
    ((r : R) + m * u) + ((r' : R) + m' * u) = ((r + r' : ℤ) : R) + ((m + m' : ℤ) : R) * u := by
  rw [Consolidation.cast_add, ← Consolidation.cast_add_mul]; ac_rfl

private theorem int_add_leaf (a r m : ℤ) (u : R) :
    (a : R) + ((r : R) + m * u) = ((a + r : ℤ) : R) + (m : R) * u := by
  rw [Consolidation.cast_add]; ac_rfl

private theorem leaf_add_int (a r m : ℤ) (u : R) :
    ((r : R) + m * u) + a = ((r + a : ℤ) : R) + (m : R) * u := by
  rw [Consolidation.cast_add]; ac_rfl

private theorem int_mul_leaf (a m : ℤ) (u : R) :
    (a : R) * (((0 : ℤ) : R) + m * u) = ((0 : ℤ) : R) + ((a * m : ℤ) : R) * u := by
  rw [Consolidation.zero_add, Consolidation.zero_add, Consolidation.cast_mul,
    Consolidation.mul_assoc]

private theorem leaf_mul_int (a m : ℤ) (u : R) :
    (((0 : ℤ) : R) + m * u) * a = ((0 : ℤ) : R) + ((m * a : ℤ) : R) * u := by
  rw [Consolidation.zero_add, Consolidation.zero_add, Consolidation.cast_mul,
    Consolidation.mul_assoc, Consolidation.mul_assoc, Consolidation.cast_comm a u]

/-- Leaves combine to what their sum is worth. -/
theorem addLeaf_spec {s t u : Term} (h : addLeaf s t = some u) :
    ∃ x y, eval I s = some x ∧ eval I t = some y ∧ eval I u = some (x + y) := by
  unfold addLeaf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [eval, Option.some.injEq, exists_and_left, exists_eq_left']
  · exact Consolidation.cast_add _ _
  · exact (int_add_leaf _ _ _ _).symm
  · exact (leaf_add_int _ _ _ _).symm
  · exact (leaf_add _ _ _ _ _).symm
  · exact (int_add_leaf _ _ _ _).symm
  · exact (leaf_add_int _ _ _ _).symm
  · exact (leaf_add _ _ _ _ _).symm

/-- Leaves combine to what their product is worth. -/
theorem mulLeaf_spec {s t u : Term} (h : mulLeaf s t = some u) :
    ∃ x y, eval I s = some x ∧ eval I t = some y ∧ eval I u = some (x * y) := by
  unfold mulLeaf at h
  split at h <;> (try split_ifs at h with hr) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> (try subst hr) <;>
    simp only [eval, Option.some.injEq, exists_and_left, exists_eq_left']
  · exact Consolidation.cast_mul _ _
  · exact (int_mul_leaf _ _ _).symm
  · exact (leaf_mul_int _ _ _).symm
  · exact (int_mul_leaf _ _ _).symm
  · exact (leaf_mul_int _ _ _).symm

end Laws

/-! ## The rules -/

/-- `i ↦ C(0, 1)`, `j ↦ SD(0, 1)`. -/
def unitRule : Rule where
  name := "unit"
  apply
    | basis .i => some (c 0 1)
    | basis .j => some (sd 0 1)
    | _ => none

/-- `s + t ↦ s ⊕ t`. -/
def addRule : Rule where
  name := "add"
  apply
    | add s t => addLeaf s t
    | _ => none

/-- `s · t ↦ s ⊗ t`. -/
def mulRule : Rule where
  name := "mul"
  apply
    | mul s t => mulLeaf s t
    | _ => none

/-- `(x + s) + t ↦ x + (s ⊕ t)`. -/
def addAssocLeft : Rule where
  name := "add-assoc-left"
  apply
    | add (add x s) t => (addLeaf s t).map (add x)
    | _ => none

/-- `s + (t + x) ↦ (s ⊕ t) + x`. -/
def addAssocRight : Rule where
  name := "add-assoc-right"
  apply
    | add s (add t x) => (addLeaf s t).map (add · x)
    | _ => none

/-- `(s + x) + t ↦ x + (s ⊕ t)`. -/
def addCommLeft : Rule where
  name := "add-comm-left"
  apply
    | add (add s x) t => (addLeaf s t).map (add x)
    | _ => none

/-- `s + (x + t) ↦ (s ⊕ t) + x`. -/
def addCommRight : Rule where
  name := "add-comm-right"
  apply
    | add s (add x t) => (addLeaf s t).map (add · x)
    | _ => none

/-- `(x · s) · t ↦ x · (s ⊗ t)`. -/
def mulAssocLeft : Rule where
  name := "mul-assoc-left"
  apply
    | mul (mul x s) t => (mulLeaf s t).map (mul x)
    | _ => none

/-- `s · (t · x) ↦ (s ⊗ t) · x`. -/
def mulAssocRight : Rule where
  name := "mul-assoc-right"
  apply
    | mul s (mul t x) => (mulLeaf s t).map (mul · x)
    | _ => none

/-- The consolidation pass, in the order its rules are tried at one position. -/
def consolidation : List Rule :=
  [unitRule, addRule, mulRule, addAssocLeft, addAssocRight, addCommLeft, addCommRight,
    mulAssocLeft, mulAssocRight]

/-! ## Every rule shrinks the weight -/

theorem consolidation_shrinks : Shrinks consolidation := by
  intro r hr t t' h
  simp only [consolidation, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [unitRule, addRule, mulRule, addAssocLeft, addAssocRight, addCommLeft, addCommRight,
      mulAssocLeft, mulAssocRight] at h <;> split at h <;>
    try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at h
  all_goals first
    | (subst h; simp [weight])
    | (have := weight_addLeaf h; simp only [weight]; omega)
    | (have := weight_mulLeaf h; simp only [weight]; omega)
    | (obtain ⟨u, hu, rfl⟩ := h; have := weight_addLeaf hu; simp only [weight]; omega)
    | (obtain ⟨u, hu, rfl⟩ := h; have := weight_mulLeaf hu; simp only [weight]; omega)

/-! ## Every rule keeps the value -/

section Sound

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)

/-! The chain rules, on values that may be missing: `v` is the value of the term the leaves cross. -/

private theorem add_assoc_left (v : Option R) (y z : R) :
    op2 (· + ·) (op2 (· + ·) v (some y)) (some z) = op2 (· + ·) v (some (y + z)) := by
  cases v <;> simp [Consolidation.add_assoc]

private theorem add_assoc_right (v : Option R) (y z : R) :
    op2 (· + ·) (some y) (op2 (· + ·) (some z) v) = op2 (· + ·) (some (y + z)) v := by
  cases v <;> simp [Consolidation.add_assoc]

private theorem add_comm_left (v : Option R) (y z : R) :
    op2 (· + ·) (op2 (· + ·) (some y) v) (some z) = op2 (· + ·) v (some (y + z)) := by
  cases v <;> simp only [op2_some, op2_none_left, op2_none_right, Option.some.injEq]
  ac_rfl

private theorem add_comm_right (v : Option R) (y z : R) :
    op2 (· + ·) (some y) (op2 (· + ·) v (some z)) = op2 (· + ·) (some (y + z)) v := by
  cases v <;> simp only [op2_some, op2_none_left, op2_none_right, Option.some.injEq]
  ac_rfl

private theorem mul_assoc_left (v : Option R) (y z : R) :
    op2 (· * ·) (op2 (· * ·) v (some y)) (some z) = op2 (· * ·) v (some (y * z)) := by
  cases v <;> simp [Consolidation.mul_assoc]

private theorem mul_assoc_right (v : Option R) (y z : R) :
    op2 (· * ·) (some y) (op2 (· * ·) (some z) v) = op2 (· * ·) (some (y * z)) v := by
  cases v <;> simp [Consolidation.mul_assoc]

theorem consolidation_sound :
    ∀ r ∈ consolidation, ∀ t t', r.apply t = some t' → eval I t = eval I t' := by
  intro r hr t t' h
  simp only [consolidation, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [unitRule, addRule, mulRule, addAssocLeft, addAssocRight, addCommLeft, addCommRight,
      mulAssocLeft, mulAssocRight] at h <;> split at h <;>
    try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at h
  · subst h; simp [eval, Consolidation.zero_add, Consolidation.one_mul]
  · subst h; simp [eval, Consolidation.zero_add, Consolidation.one_mul]
  · obtain ⟨x, y, hx, hy, hu⟩ := addLeaf_spec I h; simp [eval, hx, hy, hu]
  · obtain ⟨x, y, hx, hy, hu⟩ := mulLeaf_spec I h; simp [eval, hx, hy, hu]
  all_goals obtain ⟨u, hu, rfl⟩ := h
  · obtain ⟨y, z, hy, hz, hu'⟩ := addLeaf_spec I hu
    simp only [eval, hy, hz, hu', add_assoc_left]
  · obtain ⟨y, z, hy, hz, hu'⟩ := addLeaf_spec I hu
    simp only [eval, hy, hz, hu', add_assoc_right]
  · obtain ⟨y, z, hy, hz, hu'⟩ := addLeaf_spec I hu
    simp only [eval, hy, hz, hu', add_comm_left]
  · obtain ⟨y, z, hy, hz, hu'⟩ := addLeaf_spec I hu
    simp only [eval, hy, hz, hu', add_comm_right]
  · obtain ⟨y, z, hy, hz, hu'⟩ := mulLeaf_spec I hu
    simp only [eval, hy, hz, hu', mul_assoc_left]
  · obtain ⟨y, z, hy, hz, hu'⟩ := mulLeaf_spec I hu
    simp only [eval, hy, hz, hu', mul_assoc_right]

end Sound

/-! ## The pass -/

/-- Run consolidation to the end: the final term, and the log of every step. -/
def consolidate (t : Term) : Term × List Step := run consolidation consolidation_shrinks t

/-- When consolidation stops, no rule applies anywhere. -/
theorem consolidate_normal (t : Term) : steps consolidation (consolidate t).1 = [] :=
  run_normal _ _ t

/-- Consolidation keeps the value, in every algebra with the consolidation laws. -/
theorem eval_consolidate {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)
    (t : Term) : eval I (consolidate t).1 = eval I t :=
  eval_run I consolidation_shrinks (consolidation_sound I) t

-- `i·3 + 2` consolidates to `C(2, 3)`.
#guard (consolidate (add (mul (basis .i) (int 3)) (int 2))).1 == c 2 3

-- Its log: one rule per step, innermost first, and the auditor accepts it.
#guard (consolidate (add (mul (basis .i) (int 3)) (int 2))).2.map (·.rule) == ["unit", "mul", "add"]
#guard (consolidate (add (mul (basis .i) (int 3)) (int 2))).2.map (·.path) ==
  [[.left, .left], [.left], []]
#guard replay consolidation (add (mul (basis .i) (int 3)) (int 2))
  (consolidate (add (mul (basis .i) (int 3)) (int 2))).2 == some (c 2 3)

-- `2 + (x + i)`: the `2` and the `i` meet across `x`, by commuting `+`.
#guard (consolidate (add (int 2) (add (var "x") (basis .i)))).1 == add (c 2 1) (var "x")

-- `i · j` stays apart: no rule assumes `·` commutes or that `i` and `j` combine.
#guard (consolidate (mul (basis .i) (basis .j))).1 == mul (c 0 1) (sd 0 1)

end Cott.IR
