import Distinctions.Retire
import Distinctions.RetireGates
import Lean.Data.Json

/-! Reads one circuit per line and writes one answer per line. See README.md. The answers come from `Distinctions.Retire`, and `Distinctions/RetireProof.lean` proves them. Circuits with a list of gates are answered by `Distinctions.RetireGates`, with its own proof. -/

open Lean

def pair (j : Json) : Except String (Int × Int) := do
  let a ← j.getArr?
  if h : a.size = 2 then return (← a[0].getInt?, ← a[1].getInt?) else throw "a turn is not a pair"

/-! ## Circuits with a list of gates -/

namespace Gates
open Distinctions.RetireGates

/-- `CZ` and `SWAP` are written with the other gates. -/
def gate (j : Json) : Except String (List Gate) := do
  let a ← j.getArr?
  let some name := a[0]? | throw "an empty gate"
  let name := (← name.getStr?).toLower
  let wire (k : Nat) : Except String Nat := match a[k]? with | some w => w.getNat? | none => throw s!"{name} needs more wires"
  let size (n : Nat) : Except String Unit := if a.size = n then return () else throw s!"{name} has the wrong number of parts"
  let single (l : Local) : Except String (List Gate) := do size 2; return [.one (← wire 1) l]
  match name with
  | "id" => size 2; let _ ← wire 1; return []
  | "h" => single .h
  | "x" => single .x
  | "y" => single .y
  | "z" => single .z
  | "s" => single .s
  | "sdg" => single .sdg
  | "t" => single .t
  | "tdg" => single .tdg
  | "turn" =>
    size 4
    let (p, q) ← pair (Json.arr (a.extract 2 4))
    return [.one (← wire 1) (.turn p q)]
  | "cx" => size 3; return [.cx (← wire 1) (← wire 2)]
  | "cz" => size 3; let t ← wire 2; return [.one t .h, .cx (← wire 1) t, .one t .h]
  | "swap" => size 3; let c ← wire 1; let t ← wire 2; return [.cx c t, .cx t c, .cx c t]
  | _ => throw s!"the gate {name} is not supported"

/-- Without `from`, the last gate that joins the record to another wire. -/
def parse (j : Json) : Except String Case := do
  let raw := (← (← j.getObjVal? "gates").getArr?)
  let gates ← raw.mapM gate
  let A ← (← j.getObjVal? "record").getNat?
  let last := (List.range gates.size).filter fun k => gates[k]!.any fun g => g.wires.length == 2 && g.wires.contains A
  let start ← match j.getObjVal? "from" with
    | .ok k => k.getNat?
    | .error _ => match last.getLast? with
      | some k => return ← done gates A k
      | none => throw "no gate joins the record to another wire"
  done gates A start
where
  done (gates : Array (List Gate)) (A k : Nat) : Except String Case := do
    if k ≥ gates.size then throw "\"from\" is not the number of a gate"
    let L := gates.toList
    let N := (L.flatten.flatMap Gate.wires).foldl max A + 1
    return ⟨N, A, (L.take k).flatten, (L.drop k).flatten⟩

/-- `(u + v·√2)/n` in lowest terms, for a number that is real, divided by twice the size `p·√2^t`. -/
def real (w : W) (p : Int) (t : Nat) : String × Float :=
  -- w = a + (b - d)/√2 = (2a + (b - d)√2)/2
  let (u, v) := (2 * w.a, w.b - w.d)
  let (u, v) := if t % 2 = 1 then (2 * v, u) else (u, v)
  let n := 4 * p * 2 ^ ((t + 1) / 2)
  let g : Int := Int.gcd (Int.gcd u v) n
  let (u, v, n) := (u / g, v / g, n / g)
  let text := if v = 0 then s!"{u}/{n}" else s!"({u}{if v < 0 then "-" else "+"}{v.natAbs}*sqrt2)/{n}"
  -- the decimal is only for reading; divide first, so that large numbers do not overflow
  let part (a : Int) : Float := Float.ofInt (a * 10 ^ 15 / n) / 1e15
  (text, part u + part v * Float.sqrt 2)

def weight (L : List Gate) : Int × Nat :=
  L.foldl (fun (p, t) g => match g with
    | .one _ .t => (p, t + 1)
    | .one _ .tdg => (p, t + 1)
    | .one _ (.turn a b) => (p * (a * a + b * b), t)
    | _ => (p, t)) (1, 0)

def explain (c : Case) : String :=
  let r := c.report
  let (p, t) := weight (c.before ++ c.after)
  match r.verdict with
  | .retire => (Json.mkObj [("verdict", "RETIRE")]).compress
  | .keep =>
    let ins := [(Input.zero, "0"), (.one, "1"), (.plus, "+"), (.minus, "-"), (.plusI, "+i"), (.minusI, "-i")]
    let outs := [(Outcome.zero, "0"), (.plus, "+"), (.plusI, "+i")]
    let all := ins.flatMap fun (v, a) => outs.filterMap fun (o, b) =>
      let g := r.gap v o
      if g = W.zero then none else some (a, b, real g p t)
    match all with
    | [] => (Json.mkObj [("verdict", "KEEP")]).compress
    | m :: all =>
      let (a, b, text, x) := all.foldl (fun m t => if m.2.2.2.abs + 1e-9 < t.2.2.2.abs then t else m) m
      (Json.mkObj [("verdict", "KEEP"), ("input", a), ("outcome", b), ("gap", text), ("about", s!"{x}")]).compress

def most : Nat → List Gate → Table → Nat × Table
  | _, [], T => (T.length, T)
  | seen, g :: L, T =>
    let (n, T) := most (mark seen g.wires) L T
    let T := pull g T
    (max n T.length, closeNew seen g.wires T)

def terms (c : Case) : Nat :=
  [(1, 0), (0, 1), (1, 1)].foldl (init := 0) fun n (a, e) =>
    let (k, T) := most (seenAfter c.before) c.after [⟨a, e, W.one⟩]
    max n (max k (most 1 c.before (differ c.A T)).1)

/-- The answer and, if asked for, the number of terms. -/
def answer (j : Json) (why stats : Bool) : Except String (String × Nat) := do
  let c ← parse j
  let some v := classify c | throw "not a circuit"
  return (if why then explain c else match v with | .retire => "RETIRE" | .keep => "KEEP", if stats then terms c else 0)
end Gates

/-! ## Circuits of meetings and turns -/

open Distinctions.Retire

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
    if let .ok j := Json.parse line then
      if (j.getObjVal? "gates").isOk then
        match Gates.answer j (args.contains "--explain") (args.contains "--stats") with
        | .error m => return ← fail m
        | .ok (text, n) =>
          out.putStrLn text
          peak := max peak n
        continue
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
