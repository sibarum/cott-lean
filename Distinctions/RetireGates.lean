/-!
# The same question for circuits with complex gates

`Retire.lean` is for real turns and flips by the signal. Here the gates are those of a circuit designer: `H`, `X`, `Y`, `Z`, `S`, `T` and their inverses, real turns, and `CX` between any two wires. Wire `0` is the signal. The other wires are records, which start blank and are not looked at.

**The question**: from some step on, can the record `A` be a fresh one? `classify` answers, and `RetireGatesProof.lean` proves the answer right. This file does not use Mathlib.

**How**: as in `Retire.lean`. A test at the end is followed back to the start, as a sum of terms. In a term each wire is flipped or not and signed or not. Only three things are new:

* **The numbers** are `a + bω + cω² + dω³` with whole `a, b, c, d`, where `ω` is an eighth of a full turn in the complex plane, so `ω⁴ = −1` (`W`). They are exact.
* **A gate on one wire** is a short list for each of the four kinds (`row`). `T` makes two terms of one, and only if the wire is flipped.
* **The difference** of the two circuits (`differ`): a fresh record drops the terms that flip it, and does not see a sign.

With complex tests, a difference that a reference can show is also shown by the signal alone. So there are two answers and not three.
-/

namespace Distinctions.RetireGates

/-- `a + bω + cω² + dω³`. -/
structure W where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, DecidableEq

namespace W
def zero : W := ⟨0, 0, 0, 0⟩
def one : W := ⟨1, 0, 0, 0⟩
def neg (u : W) : W := ⟨-u.a, -u.b, -u.c, -u.d⟩
def add (u v : W) : W := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩
def mul (u v : W) : W :=
  ⟨u.a * v.a - u.b * v.d - u.c * v.c - u.d * v.b, u.a * v.b + u.b * v.a - u.c * v.d - u.d * v.c,
   u.a * v.c + u.b * v.b + u.c * v.a - u.d * v.d, u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a⟩
def int (n : Int) : W := ⟨n, 0, 0, 0⟩
/-- The imaginary unit, `ω²`. -/
def i : W := ⟨0, 0, 1, 0⟩
/-- The square root of two, `ω − ω³`. -/
def root : W := ⟨0, 1, 0, -1⟩
end W

/-! ## Gates -/

inductive Local where
  | h | x | y | z | s | sdg | t | tdg
  | turn (p q : Int)
  deriving Repr, DecidableEq

inductive Gate where
  | one (k : Nat) (l : Local)
  | cx (c t : Nat)
  deriving Repr, DecidableEq

def Gate.wires : Gate → List Nat
  | .one k _ => [k]
  | .cx c t => [c, t]

/-- What a gate makes of a wire that is flipped if `a` and signed if `e`, when read backwards: a list of the kinds that come out, with their numbers. All are `scale` times too large. -/
def row (l : Local) (a e : Bool) : List (Bool × Bool × W) :=
  match l with
  | .h => [(e, a, if a && e then W.one.neg else W.one)]
  | .x => [(a, e, if e then W.one.neg else W.one)]
  | .y => [(a, e, if a ^^ e then W.one.neg else W.one)]
  | .z => [(a, e, if a then W.one.neg else W.one)]
  | .s => if a then [(a, !e, W.i)] else [(a, e, W.one)]
  | .sdg => if a then [(a, !e, W.i.neg)] else [(a, e, W.one)]
  | .t => if a then [(a, e, W.one), (a, !e, W.i)] else [(a, e, W.root)]
  | .tdg => if a then [(a, e, W.one), (a, !e, W.i.neg)] else [(a, e, W.root)]
  | .turn p q =>
    if a == e then [(a, e, W.int (p * p + q * q))]
    else [(a, e, W.int (p * p - q * q)), (!a, !e, W.int (if a then -(2 * p * q) else 2 * p * q))]

def Local.scale : Local → W
  | .t => W.root
  | .tdg => W.root
  | .turn p q => W.int (p * p + q * q)
  | _ => W.one

/-! ## Terms -/

/-- One term. Wire `k` is flipped if bit `k` of `x` is set, and signed if bit `k` of `z` is. -/
structure Term where
  x : Nat
  z : Nat
  c : W
  deriving Repr

abbrev Table := List Term

def Term.before (t u : Term) : Bool := if t.x != u.x then t.x < u.x else t.z ≤ u.z

def push (t : Term) (T : Table) : Table := if t.c = W.zero then T else t :: T

/-- Adds up neighbours of the same kind. -/
def squash : Term → Table → Table → Table
  | t, [], out => push t out
  | t, u :: T, out => if t.x = u.x ∧ t.z = u.z then squash { t with c := t.c.add u.c } T out else squash u T (push t out)

def tidy (T : Table) : Table :=
  match T.mergeSort Term.before with
  | [] => []
  | t :: T => squash t T []

/-- Make bit `k` of `n` be `b`. -/
def put (n k : Nat) (b : Bool) : Nat := if n.testBit k = b then n else n ^^^ 2 ^ k

/-! ## One step back -/

def pull (g : Gate) (T : Table) : Table :=
  match g with
  | .one k l => tidy (T.flatMap fun t => (row l (t.x.testBit k) (t.z.testBit k)).map fun r => ⟨put t.x k r.1, put t.z k r.2.1, r.2.2.mul t.c⟩)
  | .cx c g => T.map fun t => ⟨put t.x g (t.x.testBit g ^^ t.x.testBit c), put t.z c (t.z.testBit c ^^ t.z.testBit g), t.c⟩

/-- The wire `k` is blank: terms that flip it are gone, and its sign does nothing. -/
def close (k : Nat) (T : Table) : Table := tidy ((T.filter fun t => !t.x.testBit k).map fun t => { t with z := put t.z k false })

def mark (seen : Nat) (ks : List Nat) : Nat := ks.foldl (fun s k => s ||| 2 ^ k) seen

/-- Close the wires that had no step before. -/
def closeNew (seen : Nat) (ks : List Nat) (T : Table) : Table := ks.foldr (fun k T => if seen.testBit k then T else close k T) T

def back : Nat → List Gate → Table → Table
  | _, [], T => T
  | seen, g :: L, T => closeNew seen g.wires (pull g (back (mark seen g.wires) L T))

/-! ## The difference of the two circuits -/

/-- Read with the record `A` as it is, minus read with a blank one in its place. -/
def differ (A : Nat) (T : Table) : Table :=
  tidy (T.flatMap fun t => if t.x.testBit A then [t] else if t.z.testBit A then [t, { t with z := put t.z A false, c := t.c.neg }] else [])

def seenAfter (P : List Gate) : Nat := P.foldl (fun s g => mark s g.wires) 1

/-- The steps `P`, and then `S` with the record `A` or a fresh one. The test at the end flips the signal if `a` and signs it if `e`. -/
def change (P S : List Gate) (A : Nat) (a e : Bool) : Table :=
  back 1 P (differ A (back (seenAfter P) S [⟨a.toNat, e.toNat, W.one⟩]))

def total : List W → W := List.foldr W.add W.zero

/-- What is left at the start for one of the four kinds. There are `N` wires, and the fresh one is wire `N`. -/
def coef (N : Nat) (T : Table) (a e : Bool) : W :=
  total ((T.filter fun t => t.x.testBit 0 == a && t.z.testBit 0 == e && (List.range N).all fun j => !t.x.testBit (j + 1)).map Term.c)

/-- The four numbers: nothing, flipped, signed, both. -/
structure Four where
  n : W
  x : W
  z : W
  j : W
  deriving Repr, DecidableEq

def four (N : Nat) (T : Table) : Four := ⟨coef N T false false, coef N T true false, coef N T false true, coef N T true true⟩

def Four.zero (f : Four) : Bool := f.n = W.zero ∧ f.x = W.zero ∧ f.z = W.zero ∧ f.j = W.zero

/-- The change seen by each of the four tests. -/
structure Report where
  n : Four
  x : Four
  z : Four
  j : Four
  deriving Repr

/-! ## A circuit -/

/-- `N` wires. From the step after `before` on, the record `A` is to be a fresh one. -/
structure Case where
  N : Nat
  A : Nat
  before : List Gate
  after : List Gate
  deriving Repr

def Local.fine : Local → Bool
  | .turn p q => p != 0 || q != 0
  | _ => true

def Gate.fine (N : Nat) : Gate → Bool
  | .one k l => k < N && l.fine
  | .cx c t => c < N && t < N && c != t

def Case.fine (c : Case) : Bool := c.A != 0 && c.A < c.N && c.before.all (·.fine c.N) && c.after.all (·.fine c.N)

def Case.report (c : Case) : Report :=
  let f a e := four c.N (change c.before c.after c.A a e)
  ⟨f false false, f true false, f false true, f true true⟩

inductive Verdict where
  | retire
  | keep
  deriving Repr, DecidableEq

def Report.verdict (r : Report) : Verdict := if r.n.zero && r.x.zero && r.z.zero && r.j.zero then .retire else .keep

/-- **The answer**, or `none` if this is not a circuit. -/
def classify (c : Case) : Option Verdict := if c.fine then some c.report.verdict else none

/-! ## Why not -/

inductive Input where
  | zero | one | plus | minus | plusI | minusI
  deriving Repr, DecidableEq

inductive Outcome where
  | zero | plus | plusI
  deriving Repr, DecidableEq

def Four.at (f : Four) : Input → W
  | .zero => f.n.add f.z
  | .one => f.n.add f.z.neg
  | .plus => f.n.add f.x
  | .minus => f.n.add f.x.neg
  | .plusI => f.n.add (W.i.mul f.j)
  | .minusI => f.n.add (W.i.mul f.j).neg

/-- The change of the chance of an outcome, for one input. It is twice the size of the gates too large. -/
def Report.gap (r : Report) (v : Input) : Outcome → W
  | .zero => (r.n.at v).add (r.z.at v)
  | .plus => (r.n.at v).add (r.x.at v)
  | .plusI => (r.n.at v).add (W.i.mul (r.j.at v)).neg

def size : List Gate → W
  | [] => W.one
  | .one _ l :: L => l.scale.mul (size L)
  | .cx _ _ :: L => size L

end Distinctions.RetireGates
