/-!
# A program that says whether a record can be retired

A signal meets records. Can the last meeting with the record `A` use a fresh record instead? `classify` answers, and `RetireProof.lean` proves the answer right. This file does not use Mathlib, so the program
(`tools/record-reuse`) is small.

**How**: a test of the signal at the end is followed back to the start. On the way it is a sum of terms. A term says, for the signal and for each record, whether it is flipped and whether `1` gets a sign. So each is one of four: nothing, flipped, signed, or both.

* **A meeting** moves the flip of the signal to the record, and the sign of the record to the signal (`pullMeet`). One term stays one term.
* **A turn** mixes flipped with signed, and leaves nothing and both alone (`pull`).
* **Before its first step a record is blank**: terms that flip it are gone, and its sign does nothing (`close`). So a record takes up room only between its first and its last meeting.

**Only the difference of the two circuits is followed** (`change`). After the last meeting with `A` they are the same. At that meeting the terms that do not flip the signal do not notice which record it is, and the terms that flip it are lost with a fresh record. So the difference is
the terms that flip the signal, with a flip on `A`.

All numbers are whole. The sizes of the turns are not divided out.
-/

namespace Distinctions.Retire

/-- A step: the signal turns, it meets a record, or a record turns. -/
inductive Gate where
  | turn (p q : Int)
  | meet (i : Nat)
  | spin (i : Nat) (p q : Int)
  deriving Repr, DecidableEq

/-- One term of a test. The signal is flipped if `a` and signed if `e`. Record `i` is flipped if bit `i` of `x` is set, and signed if bit `i` of `z` is. -/
structure Term where
  a : Bool
  e : Bool
  x : Nat
  z : Nat
  c : Int
  deriving Repr

abbrev Table := List Term

/-! ## Adding up terms of the same kind -/

def Term.same (t u : Term) : Bool := t.x == u.x && t.z == u.z && t.a == u.a && t.e == u.e

def Term.before (t u : Term) : Bool :=
  if t.x != u.x then t.x < u.x else if t.z != u.z then t.z < u.z else if t.a != u.a then u.a else !t.e || u.e

def push (t : Term) (T : Table) : Table := if t.c = 0 then T else t :: T

def squash : Term → Table → Table → Table
  | t, [], out => push t out
  | t, u :: T, out => if t.same u then squash { t with c := t.c + u.c } T out else squash u T (push t out)

def tidy (T : Table) : Table :=
  match T.mergeSort Term.before with
  | [] => []
  | t :: T => squash t T []

/-! ## One step back -/

/-- A turn, on something that is flipped if `a` and signed if `e`. -/
def turnTerm (p q : Int) (a e : Bool) (t : Term) (swap : Term → Term) : Table :=
  if a == e then [{ t with c := (p * p + q * q) * t.c }]
  else [{ t with c := (p * p - q * q) * t.c }, { swap t with c := (if a then -(2 * p * q) else 2 * p * q) * t.c }]

def pullMeet (i : Nat) (t : Term) : Term :=
  { t with e := t.e ^^ t.z.testBit i, x := if t.a then t.x ^^^ 2 ^ i else t.x }

def pull (g : Gate) (T : Table) : Table :=
  match g with
  | .turn p q => tidy (T.flatMap fun t => turnTerm p q t.a t.e t fun t => { t with a := !t.a, e := !t.e })
  | .meet i => T.map (pullMeet i)
  | .spin i p q => tidy (T.flatMap fun t => turnTerm p q (t.x.testBit i) (t.z.testBit i) t fun t => { t with x := t.x ^^^ 2 ^ i, z := t.z ^^^ 2 ^ i })

/-- Before its first step the record `i` is blank. -/
def close (i : Nat) (T : Table) : Table :=
  tidy ((T.filter fun t => !t.x.testBit i).map fun t => if t.z.testBit i then { t with z := t.z ^^^ 2 ^ i } else t)

def Gate.record : Gate → Option Nat
  | .turn _ _ => none
  | .meet i => some i
  | .spin i _ _ => some i

/-- The records that have had a step, as the bits of a number. -/
def Gate.mark (g : Gate) (seen : Nat) : Nat :=
  match g.record with
  | none => seen
  | some i => seen ||| 2 ^ i

def pullClose (seen : Nat) (g : Gate) (T : Table) : Table :=
  match g.record with
  | none => pull g T
  | some i => if seen.testBit i then pull g T else close i (pull g T)

/-- All steps back, from the last to the first. -/
def back : Nat → List Gate → Table → Table
  | _, [], T => T
  | seen, g :: L, T => pullClose seen g (back (g.mark seen) L T)

/-! ## The difference of the two circuits -/

/-- The steps `P`, then the meeting with `A`, then the steps `S`. The test at the end flips the signal if `a` and signs it if `e`. -/
def change (P : List Gate) (A : Nat) (S : List Gate) (a e : Bool) : Table :=
  back 0 P (((back (P.foldl (fun s g => g.mark s) 0) S [⟨a, e, 0, 0, 1⟩]).filter fun t => t.a).map fun t => { t with x := t.x ^^^ 2 ^ A })

/-- What is left at the start for one of the four kinds. There are `N` records, and the fresh one is record `N`. -/
def coef (N : Nat) (T : Table) (a e : Bool) : Int :=
  ((T.filter fun t => t.a == a && t.e == e && (List.range (N + 1)).all fun j => !t.x.testBit j).map Term.c).sum

/-- The four numbers: nothing, flipped, signed, both. -/
structure Four where
  i : Int
  x : Int
  z : Int
  j : Int
  deriving Repr, DecidableEq

def four (N : Nat) (T : Table) : Four := ⟨coef N T false false, coef N T true false, coef N T false true, coef N T true true⟩

def Four.zero (f : Four) : Bool := f.i == 0 && f.x == 0 && f.z == 0 && f.j == 0

inductive Verdict where
  | retire
  | keepLocal
  | keepJoint
  deriving Repr, DecidableEq

/-- The change seen by a flipped, a signed, and a flipped and signed test. -/
structure Report where
  flipped : Four
  signed : Four
  both : Four
  deriving Repr

def report (N : Nat) (P : List Gate) (A : Nat) (S : List Gate) : Report :=
  ⟨four N (change P A S true false), four N (change P A S false true), four N (change P A S true true)⟩

def Report.verdict (r : Report) : Verdict :=
  if r.flipped.zero && r.signed.zero then (if r.both.zero then .retire else .keepJoint) else .keepLocal

/-! ## Reading a circuit -/

structure Case where
  meetings : List Nat
  signal : List (Int × Int)
  spins : List (Int × Int)

/-- A record turns right after each meeting that is not its last. Then the signal turns, except at the end. -/
def steps : List Nat → List (Int × Int) → List (Int × Int) → Option (List Gate)
  | [m], [], [] => some [.meet m]
  | m :: m' :: ms, u :: us, ss =>
    if (m' :: ms).contains m then
      match ss with
      | s :: ss => (steps (m' :: ms) us ss).map fun L => .meet m :: .spin m s.1 s.2 :: .turn u.1 u.2 :: L
      | [] => none
    else (steps (m' :: ms) us ss).map fun L => .meet m :: .turn u.1 u.2 :: L
  | _, _, _ => none

/-- Cut a circuit at the last meeting with `A`. -/
def cut (A : Nat) : List Gate → Option (List Gate × List Gate)
  | [] => none
  | g :: L =>
    match cut A L with
    | some (P, S) => some (g :: P, S)
    | none => if g = .meet A then some ([], L) else none

/-- The turn is not `(0, 0)`, and the record is one of the first `N`. -/
def Gate.fine (N : Nat) : Gate → Bool
  | .turn p q => p != 0 || q != 0
  | .meet i => i < N
  | .spin i p q => i < N && (p != 0 || q != 0)

/-- A circuit that was read and checked, cut at the last meeting with record `0`. -/
structure Ready where
  N : Nat
  P : List Gate
  S : List Gate

def ready (c : Case) : Option Ready := do
  let L ← steps c.meetings c.signal c.spins
  let (P, S) ← cut 0 L
  let N := c.meetings.foldl max 0 + 1
  if P.all (·.fine N) && S.all (·.fine N) && S.all (·.record != some 0) then some ⟨N, P, S⟩ else none

/-- **The answer**, or `none` if the input is not a circuit. -/
def classify (c : Case) : Option Verdict := (ready c).map fun r => (report r.N r.P 0 r.S).verdict

/-! ## Why not

For a circuit that cannot be changed, a test that shows it. The signal goes in as `0`, `1`, `+` or `−`, and comes out as `0` or `1`, or as `+` or `−`. Or it goes in paired with a reference, and both are asked for "the same or the opposite". -/

/-- The size that was not divided out. -/
def weight : List Gate → Int
  | [] => 1
  | .turn p q :: L => (p * p + q * q) * weight L
  | .spin _ p q :: L => (p * p + q * q) * weight L
  | .meet _ :: L => weight L

inductive Input where
  | zero
  | one
  | plus
  | minus
  deriving Repr, DecidableEq

/-- The change for one input, twice as large and with the sizes not divided out. -/
def Four.at (f : Four) : Input → Int
  | .zero => f.i + f.z
  | .one => f.i - f.z
  | .plus => f.i + f.x
  | .minus => f.i - f.x

/-- The input that shows the change best, and whether the answer is read as `+` or `−` (else as `0` or `1`). -/
def Report.best (r : Report) : Input × Bool × Int :=
  let all := [Input.zero, .one, .plus, .minus].flatMap fun v => [(v, false, r.signed.at v), (v, true, r.flipped.at v)]
  all.foldl (fun m t => if m.2.2.natAbs < t.2.2.natAbs then t else m) (.zero, false, r.signed.at .zero)

end Distinctions.Retire
