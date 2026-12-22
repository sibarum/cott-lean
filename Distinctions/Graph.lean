import Mathlib.Data.List.Count

/-!
# The graph of partitions, and perspectives on it

A graph (`Graph`) carries no values: a node is unopened, partitioned once, or partitioned both ways (`&`).
A perspective is a labelling (`Labelled`) of its nodes with values and of its partitions with operations.
What the operations do to values is given by a `Reading`, which assumes only that each operation is
commutative and has a neutral value. No associativity, no distributivity, and no law linking the two.
-/

namespace Distinctions

/-- The two ways of opening a node. Neither is privileged: each is the one the other is not. -/
inductive Op
  | split
  | polarize
  deriving DecidableEq, Repr

/-- The opposite way. -/
def Op.other : Op → Op
  | .split => .polarize
  | .polarize => .split

@[simp] theorem Op.other_other (o : Op) : o.other.other = o := by cases o <;> rfl

theorem Op.other_ne (o : Op) : o.other ≠ o := by cases o <;> decide

/-- What a perspective may do with values: join two of them either way. `join split` undoes a split
(written `+` informally) and `join polarize` undoes a polarization (`*`). -/
structure Reading (V : Type*) where
  join : Op → V → V → V
  neutral : Op → V
  join_comm : ∀ o x y, join o x y = join o y x
  neutral_join : ∀ o x, join o (neutral o) x = x

namespace Reading
variable {V : Type*} (A : Reading V)

/-- `void` is what `split` calls nothing. -/
abbrev void : V := A.neutral .split
/-- `unit` is what `polarize` calls nothing. -/
abbrev unit : V := A.neutral .polarize

theorem join_neutral (o : Op) (x : V) : A.join o x (A.neutral o) = x := by
  rw [A.join_comm, A.neutral_join]

/-- Exchange the names of the two operations. -/
def swap : Reading V where
  join o := A.join o.other
  neutral o := A.neutral o.other
  join_comm o := A.join_comm o.other
  neutral_join o := A.neutral_join o.other

end Reading

/-- The graph, with nothing known about any node but how it is opened. -/
inductive Graph
  | leaf
  /-- `partition(·) = {l, r}`: opened, one way or the other. -/
  | part (l r : Graph)
  /-- `{l, r} & {l', r'}`: one node opened both ways, without saying which is which. -/
  | link (l r l' r' : Graph)

/-- A graph with a value on every node and an operation on every partition. -/
inductive Labelled (V : Type*)
  | leaf (x : V)
  | part (o : Op) (x : V) (l r : Labelled V)
  /-- `{l, r}` is read as `o`, and so `{l', r'}` as `o.other`. -/
  | link (o : Op) (x : V) (l r l' r' : Labelled V)

namespace Labelled
variable {V : Type*}

/-- The value on the root. -/
def value : Labelled V → V
  | leaf x => x
  | part _ x _ _ => x
  | link _ x _ _ _ _ => x

/-- The graph without its labels. -/
def forget : Labelled V → Graph
  | leaf _ => .leaf
  | part _ _ l r => .part l.forget r.forget
  | link _ _ l r l' r' => .link l.forget r.forget l'.forget r'.forget

/-- Every partition joins to the value of the node it opens. -/
def Consistent (A : Reading V) : Labelled V → Prop
  | leaf _ => True
  | part o x l r => A.join o l.value r.value = x ∧ l.Consistent A ∧ r.Consistent A
  | link o x l r l' r' =>
      A.join o l.value r.value = x ∧ A.join o.other l'.value r'.value = x ∧
      l.Consistent A ∧ r.Consistent A ∧ l'.Consistent A ∧ r'.Consistent A

/-- The values on the unopened nodes. Their positions are forgotten. -/
def leaves : Labelled V → List V
  | leaf x => [x]
  | part _ _ l r => l.leaves ++ r.leaves
  | link _ _ l r l' r' => l.leaves ++ r.leaves ++ l'.leaves ++ r'.leaves

/-- Exchange the two operations' names on every partition. -/
def swap : Labelled V → Labelled V
  | leaf x => leaf x
  | part o x l r => part o.other x l.swap r.swap
  | link o x l r l' r' => link o.other x l.swap r.swap l'.swap r'.swap

/-- Exchange the two sides of every partition. -/
def mirror : Labelled V → Labelled V
  | leaf x => leaf x
  | part o x l r => part o x r.mirror l.mirror
  | link o x l r l' r' => link o x r.mirror l.mirror r'.mirror l'.mirror

@[simp] theorem value_swap (L : Labelled V) : L.swap.value = L.value := by cases L <;> rfl
@[simp] theorem value_mirror (L : Labelled V) : L.mirror.value = L.value := by cases L <;> rfl

@[simp] theorem forget_swap (L : Labelled V) : L.swap.forget = L.forget := by
  induction L <;> simp_all [swap, forget]

/-- **The names are relative.** Exchanging them everywhere leaves the graph (`forget_swap`) and every
value (`value_swap`) as they were, and is as consistent as before. Nothing in a graph says which of its
partitions are splits; only that two around one node are opposite. -/
theorem consistent_swap (A : Reading V) (L : Labelled V) :
    L.swap.Consistent A.swap ↔ L.Consistent A := by
  induction L <;> simp_all [swap, Consistent, Reading.swap]

/-- **The pairs are unordered**: no perspective can tell the two sides of a partition by order. -/
theorem consistent_mirror (A : Reading V) (L : Labelled V) :
    L.mirror.Consistent A ↔ L.Consistent A := by
  induction L with
  | leaf => rfl
  | part o x l r hl hr =>
    simp only [mirror, Consistent, value_mirror, hl, hr, A.join_comm o r.value]
    tauto
  | link o x l r l' r' hl hr hl' hr' =>
    simp only [mirror, Consistent, value_mirror, hl, hr, hl', hr', A.join_comm _ r.value,
      A.join_comm _ r'.value]
    tauto

end Labelled

end Distinctions
