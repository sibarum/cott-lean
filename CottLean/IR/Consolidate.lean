import CottLean.IR.Rewrite

/-!
# Combines, and the consolidation pass

Most rewrites join two operands of one `+` or one `·`. A **combine** says when two operands join, and
into what. From it come its rules, which find the two operands where they sit:

| rule | rewrite | law it uses |
|---|---|---|
| root | `u ∘ v ↦ w` | the combine's own |
| `-assoc-left` | `(x ∘ u) ∘ v ↦ x ∘ w` | associativity |
| `-assoc-right` | `u ∘ (v ∘ x) ↦ w ∘ x` | associativity |
| `-comm-left` | `(u ∘ x) ∘ v ↦ x ∘ w`, for `+` only | associativity, `+` commuting |
| `-comm-right` | `u ∘ (x ∘ v) ↦ w ∘ x`, for `+` only | associativity, `+` commuting |

There are no commuting rules for `·`: `(u·x)·v` would need `x·v = v·x`.

`Combine.rules_sound` and `Combine.rules_shrink` prove, once for every combine, that its rules keep the
value and shrink the weight, given only that the combine does at the root. Each pass then proves just
its combines.

## Consolidation

The first pass. Its laws are `Consolidation`'s, and nothing about quotients or powers.

| combine | rewrite | law |
|---|---|---|
| `int-add` | `m + n ↦ (m + n)` | integer arithmetic |
| `int-mul` | `m · n ↦ (m·n)` | integer arithmetic |
| `like-terms` | `m·g + n·g ↦ (m + n)·g` | integers as scalars, commuting, `1·g = g` |

In `like-terms`, an operand `g` counts as `1·g`, and `g·m` as `m·g`; a coefficient that comes to `1` is
dropped. Two numerals are left to integer and fraction arithmetic.

One rule is not a combine: `one-mul`, `1·x ↦ x` and `x·1 ↦ x`, by `1·g = g` and integers commuting.
Without it `(−1)·((−1)·x)` stops at `1·x`.
-/

set_option linter.hashCommand false

namespace Cott.IR

open Term

/-! ## The two operations a combine can join under -/

/-- `+` or `·`. -/
inductive Op where
  | add
  | mul
  deriving DecidableEq, Repr

namespace Op

/-- The node of the operation. -/
def node : Op → Term → Term → Term
  | add => .add
  | mul => .mul

/-- The two operands, if `t` is the operation's node. -/
def split : Op → Term → Option (Term × Term)
  | add, .add a b => some (a, b)
  | mul, .mul a b => some (a, b)
  | _, _ => none

/-- What the node adds to the weight. -/
def cost : Op → ℕ
  | add => 2
  | mul => 1

/-- The operation on values. -/
def fn {R : Type*} [Add R] [Mul R] : Op → R → R → R
  | add => (· + ·)
  | mul => (· * ·)

theorem split_eq_some {o : Op} {t a b : Term} (h : o.split t = some (a, b)) : t = o.node a b := by
  cases o <;> cases t <;> simp_all [split, node]

theorem weight_node (o : Op) (a b : Term) : (o.node a b).weight = a.weight + b.weight + o.cost := by
  cases o <;> rfl

theorem eval_node {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) (o : Op) (a b : Term) :
    eval I (o.node a b) = op2 o.fn (eval I a) (eval I b) := by
  cases o <;> rfl

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R]

instance : Std.Associative (α := R) (· + ·) := ⟨Consolidation.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨Consolidation.add_comm⟩

theorem fn_assoc (o : Op) (a b c : R) : o.fn (o.fn a b) c = o.fn a (o.fn b c) := by
  cases o
  exacts [Consolidation.add_assoc a b c, Consolidation.mul_assoc a b c]

/-- Associativity, on values that may be missing. -/
theorem op2_assoc (o : Op) (a b c : Option R) :
    op2 o.fn (op2 o.fn a b) c = op2 o.fn a (op2 o.fn b c) := by
  cases a <;> cases b <;> cases c <;> simp [fn_assoc]

/-- `+` commuting with associativity, on values that may be missing: `(u + x) + v = x + (u + v)`. -/
theorem op2_comm_left (a x b : Option R) :
    op2 add.fn (op2 add.fn a x) b = op2 add.fn x (op2 add.fn a b) := by
  cases a <;> cases x <;> cases b <;> simp only [op2_some, op2_none_left, op2_none_right, fn]
  ac_rfl

/-- `u + (x + v) = (u + v) + x`, on values that may be missing. -/
theorem op2_comm_right (a x b : Option R) :
    op2 add.fn a (op2 add.fn x b) = op2 add.fn (op2 add.fn a b) x := by
  cases a <;> cases x <;> cases b <;> simp only [op2_some, op2_none_left, op2_none_right, fn]
  ac_rfl

end Op

/-! ## Combines and their rules -/

/-- When two operands of `op` join, and into what. -/
structure Combine where
  /-- The name its rules are logged under. -/
  name : String
  /-- The operation it joins under. -/
  op : Op
  /-- The joined term, or `none`. -/
  apply : Term → Term → Option Term

namespace Combine

variable (k : Combine)

/-- `u ∘ v ↦ w`. -/
def root : Rule where
  name := k.name
  apply t := match k.op.split t with
    | some (u, v) => k.apply u v
    | none => none

/-- `(x ∘ u) ∘ v ↦ x ∘ w`. -/
def assocLeft : Rule where
  name := k.name ++ "-assoc-left"
  apply t := match k.op.split t with
    | some (l, v) => match k.op.split l with
      | some (x, u) => (k.apply u v).map (k.op.node x)
      | none => none
    | none => none

/-- `u ∘ (v ∘ x) ↦ w ∘ x`. -/
def assocRight : Rule where
  name := k.name ++ "-assoc-right"
  apply t := match k.op.split t with
    | some (u, r) => match k.op.split r with
      | some (v, x) => (k.apply u v).map (k.op.node · x)
      | none => none
    | none => none

/-- `(u ∘ x) ∘ v ↦ x ∘ w`. -/
def commLeft : Rule where
  name := k.name ++ "-comm-left"
  apply t := match k.op.split t with
    | some (l, v) => match k.op.split l with
      | some (u, x) => (k.apply u v).map (k.op.node x)
      | none => none
    | none => none

/-- `u ∘ (x ∘ v) ↦ w ∘ x`. -/
def commRight : Rule where
  name := k.name ++ "-comm-right"
  apply t := match k.op.split t with
    | some (u, r) => match k.op.split r with
      | some (x, v) => (k.apply u v).map (k.op.node · x)
      | none => none
    | none => none

/-- The combine's rules: the commuting ones only under `+`. -/
def rules : List Rule :=
  [k.root, k.assocLeft, k.assocRight] ++ if k.op = .add then [k.commLeft, k.commRight] else []

/-- The joined term weighs less than the node it replaces. -/
def Shrinks : Prop :=
  ∀ u v w, k.apply u v = some w → w.weight < u.weight + v.weight + k.op.cost

/-- The joined term is worth what the node was. -/
def Sound {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R) : Prop :=
  ∀ u v w, k.apply u v = some w → op2 k.op.fn (eval I u) (eval I v) = eval I w

/-! What each rule's match means. -/

theorem root_some {t t' : Term} (h : k.root.apply t = some t') :
    ∃ u v, t = k.op.node u v ∧ k.apply u v = some t' := by
  simp only [root] at h
  split at h
  · next u v hs => exact ⟨u, v, Op.split_eq_some hs, h⟩
  · cases h

theorem assocLeft_some {t t' : Term} (h : k.assocLeft.apply t = some t') :
    ∃ x u v w, t = k.op.node (k.op.node x u) v ∧ k.apply u v = some w ∧ t' = k.op.node x w := by
  simp only [assocLeft] at h
  split at h
  · next l v hs =>
    split at h
    · next x u hs' =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨x, u, v, w, by rw [Op.split_eq_some hs, Op.split_eq_some hs'], hw, rfl⟩
    · cases h
  · cases h

theorem assocRight_some {t t' : Term} (h : k.assocRight.apply t = some t') :
    ∃ u v x w, t = k.op.node u (k.op.node v x) ∧ k.apply u v = some w ∧ t' = k.op.node w x := by
  simp only [assocRight] at h
  split at h
  · next u r hs =>
    split at h
    · next v x hs' =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, v, x, w, by rw [Op.split_eq_some hs, Op.split_eq_some hs'], hw, rfl⟩
    · cases h
  · cases h

theorem commLeft_some {t t' : Term} (h : k.commLeft.apply t = some t') :
    ∃ u x v w, t = k.op.node (k.op.node u x) v ∧ k.apply u v = some w ∧ t' = k.op.node x w := by
  simp only [commLeft] at h
  split at h
  · next l v hs =>
    split at h
    · next u x hs' =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, x, v, w, by rw [Op.split_eq_some hs, Op.split_eq_some hs'], hw, rfl⟩
    · cases h
  · cases h

theorem commRight_some {t t' : Term} (h : k.commRight.apply t = some t') :
    ∃ u x v w, t = k.op.node u (k.op.node x v) ∧ k.apply u v = some w ∧ t' = k.op.node w x := by
  simp only [commRight] at h
  split at h
  · next u r hs =>
    split at h
    · next x v hs' =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, x, v, w, by rw [Op.split_eq_some hs, Op.split_eq_some hs'], hw, rfl⟩
    · cases h
  · cases h

theorem mem_rules {r : Rule} (hr : r ∈ k.rules) :
    r = k.root ∨ r = k.assocLeft ∨ r = k.assocRight ∨
      (k.op = .add ∧ (r = k.commLeft ∨ r = k.commRight)) := by
  simp only [rules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  split_ifs at hr with ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; tauto
  · simp only [List.not_mem_nil, or_false] at hr; tauto

/-- A combine that shrinks at the root shrinks wherever its rules find it. -/
theorem rules_shrink (hk : k.Shrinks) : IR.Shrinks k.rules := by
  intro r hr t t' h
  rcases k.mem_rules hr with rfl | rfl | rfl | ⟨-, rfl | rfl⟩
  · obtain ⟨u, v, rfl, hw⟩ := k.root_some h
    have := hk _ _ _ hw; rw [Op.weight_node]; omega
  · obtain ⟨x, u, v, w, rfl, hw, rfl⟩ := k.assocLeft_some h
    have := hk _ _ _ hw; simp only [Op.weight_node]; omega
  · obtain ⟨u, v, x, w, rfl, hw, rfl⟩ := k.assocRight_some h
    have := hk _ _ _ hw; simp only [Op.weight_node]; omega
  · obtain ⟨u, x, v, w, rfl, hw, rfl⟩ := k.commLeft_some h
    have := hk _ _ _ hw; simp only [Op.weight_node]; omega
  · obtain ⟨u, x, v, w, rfl, hw, rfl⟩ := k.commRight_some h
    have := hk _ _ _ hw; simp only [Op.weight_node]; omega

/-- A combine that keeps the value at the root keeps it wherever its rules find it, in every algebra
with the consolidation laws. -/
theorem rules_sound {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)
    (hk : k.Sound I) : IR.Sound I k.rules := by
  intro r hr t t' h
  rcases k.mem_rules hr with rfl | rfl | rfl | ⟨ho, rfl | rfl⟩
  · obtain ⟨u, v, rfl, hw⟩ := k.root_some h
    rw [Op.eval_node, hk _ _ _ hw]
  · obtain ⟨x, u, v, w, rfl, hw, rfl⟩ := k.assocLeft_some h
    simp only [Op.eval_node, Op.op2_assoc, hk _ _ _ hw]
  · obtain ⟨u, v, x, w, rfl, hw, rfl⟩ := k.assocRight_some h
    simp only [Op.eval_node, ← Op.op2_assoc, hk _ _ _ hw]
  · obtain ⟨u, x, v, w, rfl, hw, rfl⟩ := k.commLeft_some h
    have hk' := hk _ _ _ hw
    simp only [Op.eval_node, ← hk']
    rw [ho]; exact Op.op2_comm_left _ _ _
  · obtain ⟨u, x, v, w, rfl, hw, rfl⟩ := k.commRight_some h
    have hk' := hk _ _ _ hw
    simp only [Op.eval_node, ← hk']
    rw [ho]; exact Op.op2_comm_right _ _ _

end Combine

/-- The rules of a list of combines, in order. -/
def Combine.allRules (ks : List Combine) : List Rule := ks.flatMap Combine.rules

theorem Combine.allRules_shrink {ks : List Combine} (h : ∀ k ∈ ks, k.Shrinks) :
    IR.Shrinks (Combine.allRules ks) := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
  exact k.rules_shrink (h k hk) r hr

theorem Combine.allRules_sound {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R]
    {I : Interp R} {ks : List Combine} (h : ∀ k ∈ ks, k.Sound I) :
    IR.Sound I (Combine.allRules ks) := by
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
  exact k.rules_sound I (h k hk) r hr

/-! ## The consolidation combines -/

/-- `m + n ↦ (m + n)`, for integers. -/
def intAdd : Combine where
  name := "int-add"
  op := .add
  apply
    | int a, int b => some (int (a + b))
    | _, _ => none

/-- `m · n ↦ (m·n)`, for integers. -/
def intMul : Combine where
  name := "int-mul"
  op := .mul
  apply
    | int a, int b => some (int (a * b))
    | _, _ => none

/-- An integer, or a quotient of two integers. -/
def numeral : Term → Bool
  | int _ => true
  | div (int _) (int _) => true
  | _ => false

/-- A term read as `coefficient · g`: `m·g` and `g·m` have coefficient `m`, anything else `1`. -/
def coeff : Term → ℤ × Term
  | mul (int m) g => (m, g)
  | mul g (int m) => (m, g)
  | t => (1, t)

/-- `m·g + n·g ↦ (m + n)·g`, and `g` when `m + n = 1`. -/
def likeTerms : Combine where
  name := "like-terms"
  op := .add
  apply u v :=
    if numeral u && numeral v then none
    else if (coeff u).2 = (coeff v).2 then
      some (if (coeff u).1 + (coeff v).1 = 1 then (coeff u).2
        else mul (int ((coeff u).1 + (coeff v).1)) (coeff u).2)
    else none

/-- The consolidation combines. -/
def consolidationCombines : List Combine := [intAdd, intMul, likeTerms]

/-- `1·x ↦ x` and `x·1 ↦ x`: `1` is the unit of `·`. Not a combine: it removes an operand rather than
joining two, and it applies wherever a `1` meets a product, so it needs no associativity rules. -/
def oneMul : Rule where
  name := "one-mul"
  apply
    | mul (int 1) x => some x
    | mul x (int 1) => some x
    | _ => none

/-- The consolidation pass. -/
def consolidation : List Rule := Combine.allRules consolidationCombines ++ [oneMul]

/-! ## Every combine shrinks -/

theorem weight_coeff (t : Term) : (coeff t).2.weight ≤ t.weight := by
  unfold coeff; split <;> simp [weight] <;> omega

theorem oneMul_shrinks : Shrinks [oneMul] := by
  intro r hr t t' h
  simp only [List.mem_singleton] at hr; subst hr
  simp only [oneMul] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [weight]

theorem consolidation_shrinks : Shrinks consolidation := by
  refine Shrinks.append ?_ oneMul_shrinks
  apply Combine.allRules_shrink
  intro k hk
  simp only [consolidationCombines, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> intro u v w h
  · simp only [intAdd] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp [weight, Op.cost, intAdd]
  · simp only [intMul] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp [weight, Op.cost, intMul]
  · simp only [likeTerms] at h
    split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
    all_goals
      have := weight_coeff u; have := weight_coeff v; have := one_le_weight (coeff u).2
      have := one_le_weight v; simp only [weight, Op.cost, likeTerms]; omega

/-! ## Every combine keeps the value -/

section Sound

variable {R : Type*} [Add R] [Mul R] [IntCast R] [Consolidation R] (I : Interp R)

theorem eval_coeff (t : Term) :
    eval I t = (eval I (coeff t).2).map (fun y => ((coeff t).1 : R) * y) := by
  unfold coeff
  split
  · simp only [eval]; cases eval I _ <;> rfl
  · simp only [eval]; cases eval I _ <;> simp [Consolidation.cast_comm]
  · cases eval I _ <;> simp [Consolidation.one_mul]

theorem oneMul_sound : Sound I [oneMul] := by
  intro r hr t t' h
  simp only [List.mem_singleton] at hr; subst hr
  simp only [oneMul] at h
  split at h
  · next x =>
    simp only [Option.some.injEq] at h; subst h
    simp only [eval]; cases eval I x <;> simp [Consolidation.one_mul]
  · next x _ =>
    simp only [Option.some.injEq] at h; subst h
    simp only [eval]; cases eval I x <;> simp [← Consolidation.cast_comm, Consolidation.one_mul]
  · cases h

theorem consolidation_sound : Sound I consolidation := by
  refine Sound.append ?_ (oneMul_sound I)
  apply Combine.allRules_sound
  intro k hk
  simp only [consolidationCombines, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> intro u v w h
  · simp only [intAdd] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp [eval, Op.fn, intAdd, Consolidation.cast_add]
  · simp only [intMul] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp [eval, Op.fn, intMul, Consolidation.cast_mul]
  · simp only [likeTerms] at h
    split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
    · rw [eval_coeff I u, eval_coeff I v, ← h2]
      cases eval I (coeff u).2 <;> simp only [Option.map_none, Option.map_some, op2_none_left,
        op2_some, likeTerms, Op.fn]
      rw [Consolidation.cast_add_mul, h3, Consolidation.one_mul]
    · rw [eval_coeff I u, eval_coeff I v, ← h2]
      simp only [eval]
      cases eval I (coeff u).2 <;> simp only [Option.map_none, Option.map_some,
        op2_none_right, op2_some, likeTerms, Op.fn]
      rw [Consolidation.cast_add_mul]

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

-- `x·3 + 2 + x` consolidates to `2 + 4·x`: the two `x` terms meet across the `2`.
#guard (consolidate (add (add (mul (var "x") (int 3)) (int 2)) (var "x"))).1 ==
  add (int 2) (mul (int 4) (var "x"))

-- Its log, and the auditor accepts it.
#guard (consolidate (add (add (mul (var "x") (int 3)) (int 2)) (var "x"))).2.map (·.rule) ==
  ["like-terms-comm-left"]
#guard replay consolidation (add (add (mul (var "x") (int 3)) (int 2)) (var "x"))
  (consolidate (add (add (mul (var "x") (int 3)) (int 2)) (var "x"))).2 ==
  some (add (int 2) (mul (int 4) (var "x")))

-- `(−1)·((−1)·x)` comes to `x`: the integers meet, then the `1` goes.
#guard (consolidate (mul (int (-1)) (mul (int (-1)) (var "x")))).1 == var "x"
#guard (consolidate (mul (int (-1)) (mul (int (-1)) (var "x")))).2.map (·.rule) ==
  ["int-mul-assoc-right", "one-mul"]

-- `x·y + y·x` stays apart: no rule assumes `·` commutes.
#guard (consolidate (add (mul (var "x") (var "y")) (mul (var "y") (var "x")))).1 ==
  add (mul (var "x") (var "y")) (mul (var "y") (var "x"))

end Cott.IR
