import Ticks.Filling
import Ticks.Distance

/-!
# Running it

Every `#guard` here is evaluated when the file is built. These are checks of the definitions in `Character` on small
cases, and not proofs.
-/

set_option linter.hashCommand false

namespace Ticks

open Character

/-! ### Graphs

The sites are only a way to write a graph down. What a character gets of them is a number for each. -/

/-- All lists of `d` whole numbers whose sizes add up to at most `r`, the nearest first. -/
def ball (d r : ℕ) : List (List ℤ) :=
  let all := d.repeat (fun ls ↦ ls.flatMap fun l ↦ (List.range (2 * r + 1)).map fun (i : ℕ) ↦ ((i : ℤ) - r) :: l) [[]]
  let far (l : List ℤ) : ℕ := (l.map Int.natAbs).sum
  (List.range (r + 1)).flatMap fun k ↦ all.filter (far · = k)

def pairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun j ↦ (List.range j).map (·, j)

/-- The grid in `d` dimensions, out to `r` steps. One step is aligned, the others anti-aligned, and what they come to is
anti-aligned with each other. -/
def grid (d r : ℕ) : Graph :=
  .build (ball d r) (fun i s ↦ some (s.modify i (· + 1)))
    ([.gt, .aligned] :: List.replicate (d - 1) [.gt, .anti]) (pairs d)

/-- The triangular lattice: a third step, across. -/
def triangular (r : ℕ) : Graph :=
  .build ((ball 2 (2 * r)).filter fun s ↦ (s.getD 0 0).natAbs ≤ r ∧ (s.getD 1 0).natAbs ≤ r ∧ (s.getD 0 0 + s.getD 1 0).natAbs ≤ r)
    (fun i s ↦ let x := s.getD 0 0; let y := s.getD 1 0
      some (if i = 0 then [x + 1, y] else if i = 1 then [x, y + 1] else [x - 1, y + 1]))
    [[.gt, .aligned], [.gt, .anti], [.eq, .anti]] [(0, 1)]

/-- The hexagonal one: two sorts of place, and three steps, all from the one sort to the other. -/
def hexagonal (r : ℕ) : Graph :=
  .build ((ball 2 r).flatMap fun s ↦ [0 :: s, 1 :: s])
    (fun i s ↦ match s with
      | [0, x, y] => some (if i = 0 then [1, x, y] else if i = 1 then [1, x - 1, y] else [1, x, y - 1])
      | _ => none)
    [[.gt, .aligned], [.gt, .anti], [.gt, .anti]] (pairs 3)

/-- The same graph, with nothing said between places that are not beside each other. -/
def byStepsOnly (g : Graph) : Graph :=
  { g with laws := g.laws.filter fun k ↦ g.links.any fun l ↦ (l.src = k.a ∧ l.dst = k.b) ∨ (l.src = k.b ∧ l.dst = k.a) }

/-- The six steps of a face-centred cubic lattice, by how many of `a`, `b` and `c` they are: those three, and from one of those to another. -/
def fccSteps : List (List ℤ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 1, 0], [-1, 0, 1], [0, -1, 1]]

def fccSites (r : ℕ) : List (List ℤ) :=
  let near (s : List ℤ) := s :: fccSteps.flatMap fun t ↦ [List.zipWith (· + ·) s t, List.zipWith (· - ·) s t]
  r.repeat (fun ls ↦ (ls.flatMap near).eraseDups) [[0, 0, 0]]

/-- **The lattice to build on**: face-centred cubic, twelve places beside each, out to `r` steps. `a`, `b` and `c` go up, and the other three
stay level. Nothing is said but between neighbours. -/
def fcc (r : ℕ) : Graph :=
  .build (fccSites r) (fun i s ↦ some (List.zipWith (· + ·) s (fccSteps.getD i [])))
    [[.gt, .aligned], [.gt, .anti], [.gt, .anti], [.eq, .anti], [.eq, .anti], [.eq, .anti]] []

/-! ### Walking

Nothing here is chosen at random. -/

def beside (g : Graph) (p : Obs) : List Obs :=
  g.links.filterMap fun l ↦ if l.src = p then some l.dst else if l.dst = p then some l.src else none

/-- Stand on every place, the first revealed first. -/
def sweep (g : Graph) (c : Character) (start : Obs := 1) : Character :=
  (g.places.repeat (fun ((c, queue, done) : Character × List Obs × List Obs) ↦ match queue with
    | [] => (c, [], done)
    | p :: q => (c.stand g p, q ++ (beside g p).filter fun x ↦ x ∉ q ∧ x ∉ done ∧ x ≠ p, p :: done)) (c, [start], [])).1

/-- Always go on to the first place beside this one not stood on yet, and back when there is none: one long winding walk. -/
def wind (g : Graph) (c : Character) (start : Obs := 1) : Character :=
  ((2 * g.places).repeat (fun ((c, path, done) : Character × List Obs × List Obs) ↦ match path with
    | [] => (c, [], done)
    | p :: path => match (beside g p).find? (· ∉ done) with
      | some q => (c.stand g q, q :: p :: path, q :: done)
      | none => (c, path, done)) (c.stand g start, [start], [start])).1

/-- How many places are revealed, how many constraints known, how many broken, how many planes. -/
def census (c : Character) : ℕ × ℕ × ℕ × ℕ :=
  (((c.coordinates.toList.drop 1).filter (·.isSome)).length, c.drawn.length, c.broken, c.planes)

/-- Pairs of different places that a character gives one coordinate. -/
def alike (g : Graph) (c : Character) : ℕ :=
  ((pairs g.places).filter fun (i, j) ↦ c.met (i + 1) ∧ c.met (j + 1) ∧ c.read (i + 1) = c.read (j + 1)).length

def gradient (c : Character) (step : ℕ) : Option Turns := (c.gradients.find? (·.1 = step)).map Prod.snd

/-- Every step makes the same change wherever it is: what `Filling` asks for, so that differences along a line are in proportion. -/
def even (c : Character) : Bool :=
  let change (l : Link) : ℤ × Turns := ((c.read l.dst).scalar - (c.read l.src).scalar, (c.read l.dst).turns.less (c.read l.src).turns)
  c.links.all fun l ↦ c.links.all fun m ↦ l.step ≠ m.step ∨ change l = change m

/-- Nothing broken, no two places alike, and every step the same everywhere, whichever way it goes round. -/
def sound (g : Graph) : Bool :=
  let a := sweep g (newborn g)
  let b := wind g (newborn g)
  a.broken = 0 ∧ alike g a = 0 ∧ even a ∧ a.coordinates.toList.drop 1 = b.coordinates.toList.drop 1

#guard sound (grid 1 4)
#guard sound (grid 2 3)
#guard sound (triangular 2)
#guard sound (hexagonal 2)
#guard sound (grid 3 2)
#guard sound (fcc 1)

-- A face-centred cubic lattice needs nothing said but between neighbours. A cubic one, told only that, does not use its third dimension.
#guard (fcc 1).laws.length = (byStepsOnly (fcc 1)).laws.length
#guard let g := byStepsOnly (grid 3 2); let c := sweep g (newborn g); (c.broken, c.planes) = (0, 1) ∧ alike g c ≠ 0
-- From four dimensions nothing is broken, but some places are alike.
#guard let g := grid 4 2; let c := sweep g (newborn g); (c.broken, c.planes) = (0, 2) ∧ alike g c ≠ 0

/-! ### Neither way round is preferred -/

/-- A character that looked first at the place on along step 1, or at the one back. -/
def lookedFirst (on : Bool) : Character :=
  let g := grid 2 2
  let first := (g.links.find? fun l ↦ l.step = 1 ∧ (if on then l.src else l.dst) = 1).map fun l ↦ if on then l.dst else l.src
  sweep g (((first.map fun p ↦ reveal g (newborn g) p 1).map fun c ↦ (first.map c.learn).getD c).getD (newborn g))

-- The first turn is `+`, so which way the step on goes is only which came first. Every place is the other's, turned round.
#guard (gradient (lookedFirst true) 1, gradient (lookedFirst false) 1) = (some [1 / 2], some [-(1 / 2)])
#guard (List.range 13).all fun p ↦ (lookedFirst false).read (p + 1) = ((lookedFirst true).read (p + 1)).mirror

/-! ### Memory -/

-- Taking back every tick leaves it as it was born.
#guard let c := sweep (grid 2 2) (newborn (grid 2 2)); c.history.length.repeat back c = newborn (grid 2 2)

/-! ### The triangle -/

/-- `m` places, every two of them half a turn apart, and nothing else said. All begin the same. -/
def allApart (m : ℕ) : Character :=
  { newborn ⟨m, [], []⟩ with
    coordinates := Array.replicate (m + 1) (some ⟨0, []⟩)
    drawn := (pairs m).map fun (i, j) ↦ ⟨i + 1, .anti, j + 1⟩ }

def settleOnce (c : Character) : Character := ((List.range c.coordinates.size).drop 1).foldl heal c

-- Two places need one plane. The third needs a second one, a fourth fits in the same two, and a fifth needs a third.
#guard (List.range 6).map (fun m ↦ let c := settleOnce (allApart m); (c.broken, c.planes)) =
  [(0, 0), (0, 0), (0, 1), (0, 2), (0, 2), (0, 3)]

/-! ### A loop never rests -/

/-- Three places, each under the next. -/
def loop : Character :=
  { newborn ⟨3, [], []⟩ with
    coordinates := Array.replicate 4 (some ⟨0, []⟩)
    drawn := [⟨1, .lt, 2⟩, ⟨2, .lt, 3⟩, ⟨3, .lt, 1⟩] }

def loopAfter (rounds : ℕ) : List ℤ :=
  let c := rounds.repeat settleOnce loop
  [1, 2, 3].map fun p ↦ (c.read p).scalar

-- It climbs by three each round, for ever, and one constraint is always broken.
#guard (List.range 5).map loopAfter = [[0, 0, 0], [1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]]

/-! ### Two characters

They are in one graph, and each has its own coordinates for it. One watches the other. What passes between them is which place it went to, and
no coordinate. -/

/-- `who`, itself or another it watches, is now at `place`. -/
def at_ (c : Character) (who place : Obs) : Character := c.give who (c.read place)

def world : Graph := fcc 1
def one : Character := sweep world (newborn world)
/-- Began with another coordinate, and has `one` as its last observable, standing where both met. -/
def other : Character := at_ (sweep world (newborn world 1 ⟨40, [7 / 3]⟩ 1)) 14 1

/-- A place one step on from the first. -/
def ahead : Obs := ((world.links.find? fun l ↦ l.step = 1 ∧ l.src = 1).map Link.dst).getD 0

-- `one` goes ahead. To itself it has moved. To `other` it has not, until `other` has a tick of its own.
#guard (at_ one 0 ahead).read 0 ≠ one.read 0
#guard other.read 14 = other.read 1
-- Then both have it one step on from where they met, and they give that different coordinates.
#guard [Rel.gt, .anti].all fun r ↦ r.Holds ((at_ one 0 ahead).read 0) (one.read 1) ∧
  r.Holds ((at_ other 14 ahead).read 14) (other.read 1)
#guard (at_ one 0 ahead).read 0 ≠ (at_ other 14 ahead).read 14

/-! ### Distance -/

/-- The squared distance in space between two places of `fcc r`, where `a`, `b` and `c` are `(1, 1, 0)`, `(1, 0, 1)` and `(0, 1, 1)`, in steps.
Only to compare with: no character has it. -/
def inSpace (sites : List (List ℤ)) (p q : Obs) : ℚ :=
  let place (p : Obs) : List ℤ := match sites.getD (p - 1) [] with
    | [x, y, z] => [x + y, x + z, y + z]
    | _ => []
  let squares : List ℤ := List.zipWith (fun m n ↦ (m - n) * (m - n)) (place p) (place q)
  (squares.sum : ℚ) / 2

/-- How many pairs of places have the right distance, of how many. -/
def rightDistances (r : ℕ) (c : Character) : ℕ × ℕ :=
  let sites := fccSites r
  let ps := pairs sites.length
  ((ps.filter fun (i, j) ↦ c.distance2 (i + 1) (j + 1) = some (inSpace sites (i + 1) (j + 1))).length, ps.length)

-- Every pair, in every direction, for two characters that agree on no coordinate.
#guard (rightDistances 1 one, rightDistances 1 other) = ((78, 78), (78, 78))
#guard (List.range 13).all fun p ↦ one.read (p + 1) ≠ other.read (p + 1)

end Ticks
