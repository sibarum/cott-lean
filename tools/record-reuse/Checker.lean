import Distinctions.Retire
import Lean.Data.Json

/-! Reads one circuit per line and writes one answer per line. See README.md. The answers come from `Distinctions.Retire`, and `Distinctions/RetireProof.lean` proves them. -/

open Lean Distinctions.Retire

def pair (j : Json) : Except String (Int × Int) := do
  let a ← j.getArr?
  if h : a.size = 2 then return (← a[0].getInt?, ← a[1].getInt?) else throw "a turn is not a pair"

def list {α : Type} (j : Json) (key : String) (f : Json → Except String α) : Except String (List α) := do
  return (← (← (← j.getObjVal? key).getArr?).mapM f).toList

def parse (line : String) : Except String Case := do
  let j ← Json.parse line
  return ⟨← list j "meetings" (·.getNat?), ← list j "signal" pair, ← list j "spins" pair⟩

/-- Record 0 is met three times, and no other more than twice. -/
def inFamily (c : Case) : Bool :=
  let counts := c.meetings.foldl (fun (m : Std.HashMap Nat Nat) i => m.insert i (m.getD i 0 + 1)) {}
  counts.getD 0 0 == 3 && counts.toList.all fun (i, n) => i == 0 || n ≤ 2

def label : Verdict → String
  | .retire => "RETIRE"
  | .keepLocal => "KEEP_LOCAL"
  | .keepJoint => "KEEP_JOINT"

def fraction (a b : Int) : String :=
  let g := Int.gcd a b
  s!"{a / g}/{b / g}"

/-- The answer with a test that shows the change. The gap is the chance with A used again minus the chance with a fresh record. -/
def explain (r : Ready) : String :=
  let t := report r.N r.P 0 r.S
  let w := 2 * weight (r.P ++ r.S)
  let v := t.verdict
  let rest : List (String × Json) := match v with
    | .retire => []
    | .keepLocal =>
      let (i, sign, g) := t.best
      let i := match i with | .zero => "0" | .one => "1" | .plus => "+" | .minus => "-"
      [("input", i), ("outcome", if sign then "+" else "0"), ("gap", fraction g w)]
    | .keepJoint => [("input", "00+11"), ("outcome", "same or opposite"), ("gap", fraction t.both.j w)]
  (Json.mkObj (("verdict", label v) :: rest)).compress

/-- The most terms held at once. Only for `--stats`. -/
def most : Nat → List Gate → Table → Nat × Table
  | _, [], T => (T.length, T)
  | seen, g :: L, T =>
    let (n, T) := most (g.mark seen) L T
    let T := pullClose seen g T
    (max n T.length, T)

def terms (r : Ready) : Nat :=
  [(true, false), (false, true), (true, true)].foldl (init := 0) fun n (a, e) =>
    let (k, T) := most (r.P.foldl (fun s g => g.mark s) 0) r.S [⟨a, e, 0, 0, 1⟩]
    let (l, _) := most 0 r.P ((T.filter (·.a)).map fun t => { t with x := t.x ^^^ 1 })
    max n (max k l)

def main (args : List String) : IO UInt32 := do
  for a in args do
    unless ["--explain", "--any", "--stats"].contains a do
      IO.eprintln s!"unknown option {a}; there are --explain, --any and --stats"
      return 2
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut row := 0
  let mut peak := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    row := row + 1
    if line.trimAscii.isEmpty then continue
    let fail (m : String) : IO UInt32 := do
      out.flush
      IO.eprintln s!"line {row}: {m}"
      return 1
    match parse line with
    | .error m => return ← fail m
    | .ok c =>
      unless args.contains "--any" || inFamily c do
        return ← fail "record 0 must be met three times and the others at most twice (--any lifts this, and asks about the last meeting with record 0)"
      if args.contains "--explain" then
        match ready c with
        | none => return ← fail "not a circuit"
        | some r => out.putStrLn (explain r)
      else
        match classify c with
        | none => return ← fail "not a circuit"
        | some v => out.putStrLn (label v)
      if args.contains "--stats" then
        if let some r := ready c then peak := max peak (terms r)
  out.flush
  if args.contains "--stats" then IO.eprintln s!"{row} circuits, at most {peak} terms at once"
  return 0
