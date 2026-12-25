import Ticks.Runs

/-!
# Every walk, measured

Not part of the library: run it with `lake env lean Ticks/Study.lean`. The figures in the README come from here. The only thing chosen at
random is the coordinate a character starts with. Nothing repairs anything: a constraint once broken would stay so and be counted.
-/

open Ticks Character

def rnd (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64
def pick (s m : Nat) : Nat := (s / 2^33) % m

/-- Any scalar, and any turns in up to three planes. -/
def anyCoordinate (s : Nat) : Coordinate :=
  let a := rnd s; let b := rnd a; let d := rnd b; let e := rnd d
  ⟨(pick a 2001 : Int) - 1000, Turns.trim ((List.range (pick b 4)).map fun i =>
    ((pick (rnd (d+i)) 200 : Int) - 100 : ℚ) / (1 + pick (rnd (e+i)) 12))⟩

/-- Every walk of `steps` steps from the start: how many, how many ever had a constraint broken, and how many ever gave a place another
coordinate than `sure` does. -/
partial def walks (g : Graph) (sure : Character) (c : Character) (p steps : Nat) : Nat × Nat × Nat :=
  let c := c.stand g p
  let bad := if c.broken = 0 then 0 else 1
  let other := if (List.range g.places).all fun q => !(c.met (q+1)) || c.read (q+1) = sure.read (q+1) then 0 else 1
  if steps = 0 then (1, bad, other)
  else (beside g p).foldl (fun (n, b, o) q =>
    let (n', b', o') := walks g sure c q (steps - 1)
    (n + n', b + (if bad = 1 then n' else b'), o + (if other = 1 then n' else o'))) (0, 0, 0)

def studyWalks (nm : String) (g : Graph) (steps seed : Nat) : IO Unit := do
  let c := newborn g 1 (anyCoordinate seed)
  let (n, b, o) := walks g (sweep g c) c 1 steps
  IO.println s!"every walk of {steps}, {nm}: walks={n} ever broken={b} ever another coordinate={o}"

/-- From every place as the start, each with another random coordinate: stand on every place, by both ways of going round. -/
def studyStarts (nm : String) (g : Graph) : IO Unit := do
  let rs := (List.range g.places).map fun i =>
    let c := newborn g (i+1) (anyCoordinate (i*7919+3))
    let a := sweep g c (i+1); let b := wind g c (i+1)
    (a.broken + b.broken, decide (a.coordinates.toList.drop 1 = b.coordinates.toList.drop 1), even a)
  IO.println s!"every start, {nm}: starts={g.places} broken={rs.countP (·.1 ≠ 0)} both ways the same={rs.countP (·.2.1)} steps even={rs.countP (·.2.2)}"

/-- The steps of a graph in another order, and so the order of looking round. -/
def reorder (g : Graph) (order : List Nat) (back : Bool) : Graph :=
  let ls := order.flatMap fun i => g.links.filter (·.step = i)
  { g with links := if back then ls.filter (·.dst = 1) ++ ls.filter (·.dst ≠ 1) else ls }

def studyOrders (nm : String) (g : Graph) (n : Nat) : IO Unit := do
  let rs := (List.range n).permutations.flatMap fun o => [true, false].map fun b =>
    let c := sweep (reorder g o b) (newborn g 1 (anyCoordinate 5)); (c.broken, alike g c)
  IO.println s!"every order of the steps, {nm}: orders={rs.length} broken={rs.countP (·.1 ≠ 0)} with places alike={rs.countP (·.2 ≠ 0)}"

def studyDistance (r : Nat) (starts : List Nat) : IO Unit := do
  let g := fcc r
  let rs := starts.map fun i => rightDistances r (sweep g (newborn g (i+1) (anyCoordinate (i*7919+3))) (i+1))
  IO.println s!"distances, fcc {r}: starts={starts.length} pairs each={rs.map (·.2) |>.head?} all right={rs.countP fun x => x.1 = x.2}"

#eval studyWalks "square" (grid 2 5) 5 1
#eval studyWalks "triangular" (triangular 4) 3 2
#eval studyWalks "hexagonal" (hexagonal 4) 6 3
#eval studyWalks "cubic" (grid 3 4) 3 4
#eval studyWalks "4D" (grid 4 3) 2 5
#eval studyWalks "fcc" (fcc 3) 2 6
#eval studyStarts "square" (grid 2 3)
#eval studyStarts "triangular" (triangular 2)
#eval studyStarts "hexagonal" (hexagonal 2)
#eval studyStarts "cubic" (grid 3 2)
#eval studyStarts "4D" (grid 4 2)
#eval studyStarts "fcc" (fcc 1)
#eval studyStarts "fcc" (fcc 2)
#eval studyOrders "square" (grid 2 2) 2
#eval studyOrders "triangular" (triangular 1) 3
#eval studyOrders "hexagonal" (hexagonal 2) 3
#eval studyOrders "cubic" (grid 3 2) 3
#eval studyOrders "4D" (grid 4 2) 4
#eval studyOrders "fcc" (fcc 1) 6
#eval studyDistance 1 (List.range 13)
#eval studyDistance 2 (List.range 55)
