import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Logic.Function.Basic

/-!
# A character, and the ticks that are the only thing that changes it

* An **observable** is a number that names something, and says nothing about it.
* A **coordinate** is what a character gives an observable: a scalar, and turns in as many planes as it has needed so far.
  Whole turns count, so `0` and `1` turn are different. There is no coordinate outside a character.
* A **constraint** relates two observables: `<`, `>`, `=`, aligned, anti-aligned. None of them names a plane or a direction.
* A **character** is what it gives a coordinate to, the constraints it knows, and its history. Observable `0` is itself.
* The **graph** says which places there are and how they are joined. It has no coordinates, and coordinates never decide which places are one.
* A **tick** belongs to one character. It changes one observable once, or learns a step, and it
  carries its before and its after. `Character.apply` is the only function here that makes a changed character.

What one tick decides is `heal`: one place, against its own constraints, read as they were before the tick.

**No way round is built in.** A new plane has no direction until something is turned in it, and the first turn is what `+` means there.
What a step changed the first time is its **gradient**, and the same step taken back is the negative.
-/

namespace Ticks

abbrev Obs := Nat

/-- Turns, a plane at a time. A plane not mentioned is one with no turn in it. -/
abbrev Turns := List ℚ

namespace Turns

def at_ (t : Turns) (k : ℕ) : ℚ := t.getD k 0

/-- With no empty planes at the end, so that equal turns are equal lists. -/
def trim (t : Turns) : Turns := (t.reverse.dropWhile (· = 0)).reverse

def zip (f : ℚ → ℚ → ℚ) (a b : Turns) : Turns :=
  trim ((List.range (max a.length b.length)).map fun k ↦ f (at_ a k) (at_ b k))

def plus : Turns → Turns → Turns := zip (· + ·)
def less : Turns → Turns → Turns := zip (· - ·)
/-- `by_` in plane `k` alone. -/
def only (k : ℕ) (by_ : ℚ) : Turns := List.replicate k 0 ++ [by_]

end Turns

/-- What a character gives an observable. Only the order of scalars is ever used. -/
structure Coordinate where
  scalar : ℤ
  turns : Turns
deriving DecidableEq, Inhabited

/-- How far round `a` is from `b` in plane `k`. -/
def Coordinate.gap (a b : Coordinate) (k : ℕ) : ℚ := |a.turns.at_ k - b.turns.at_ k|

/-- The five constraints. -/
inductive Rel
  | lt | gt | eq | aligned | anti
deriving DecidableEq

/-- The same constraint, said from the other end. -/
def Rel.flip : Rel → Rel
  | lt => gt
  | gt => lt
  | r => r

/-- Aligned is less than half a turn apart in every plane. Anti-aligned is half a turn apart: in one plane at least, and
no further in any. -/
def Rel.Holds (a : Coordinate) : Rel → Coordinate → Prop
  | lt, b => a.scalar < b.scalar
  | gt, b => b.scalar < a.scalar
  | eq, b => a.scalar = b.scalar
  | aligned, b => ∀ k ∈ List.range (max a.turns.length b.turns.length), a.gap b k < 1 / 2
  | anti, b => (∀ k ∈ List.range (max a.turns.length b.turns.length), a.gap b k ≤ 1 / 2) ∧
      ∃ k ∈ List.range (max a.turns.length b.turns.length), a.gap b k = 1 / 2

instance (a : Coordinate) (r : Rel) (b : Coordinate) : Decidable (r.Holds a b) := by
  cases r <;> unfold Rel.Holds <;> infer_instance

theorem flip_holds (a b : Coordinate) (r : Rel) : r.flip.Holds b a ↔ r.Holds a b := by
  cases r <;> simp [Rel.flip, Rel.Holds, Coordinate.gap, eq_comm, abs_sub_comm, max_comm]

structure Constraint where
  a : Obs
  rel : Rel
  b : Obs
deriving DecidableEq

/-- `dst` is one step on from `src`, and so `src` is one step back from `dst`. `step` says which of the steps it is. -/
structure Link where
  step : ℕ
  src : Obs
  dst : Obs
deriving DecidableEq

/-- **The world**: which places there are, what is a step from what, and the constraints between them. It has no coordinates, and no
character changes it. Two places are two because the graph has two, whatever anyone reads there. -/
structure Graph where
  /-- Places are `1` to `places`. -/
  places : ℕ
  links : List Link
  laws : List Constraint

/-- A graph from any list of sites, and what is a step on from each. `kinds` says what the place stepped to is to the place stepped
from, and `apart` which steps are at right angles: on or back, the places they come to are anti-aligned with each other. -/
def Graph.build {S : Type} [DecidableEq S] (sites : List S) (step : ℕ → S → Option S) (kinds : List (List Rel))
    (apart : List (ℕ × ℕ)) : Graph :=
  let name (s : S) : Option Obs := (sites.findIdx? (· = s)).map (· + 1)
  let links := sites.flatMap fun s ↦ (List.range kinds.length).filterMap fun i ↦ do
    return ⟨i, ← name s, ← name (← step i s)⟩
  let onward (i : ℕ) (p : Obs) : Option Obs := (links.find? fun l ↦ l.step = i ∧ l.src = p).map Link.dst
  let backward (i : ℕ) (p : Obs) : Option Obs := (links.find? fun l ↦ l.step = i ∧ l.dst = p).map Link.src
  { places := sites.length
    links := links
    laws := (links.flatMap fun l ↦ (kinds.getD l.step []).map (⟨l.dst, ·, l.src⟩)) ++
      (List.range sites.length).flatMap fun p ↦ apart.flatMap fun (i, j) ↦
        [(onward, onward), (backward, backward), (onward, backward), (backward, onward)].filterMap fun (f, h) ↦ do
          return ⟨← f i (p + 1), .anti, ← h j (p + 1)⟩ }

/-- One change. There is a before and an after, and nothing in between. -/
inductive Tick
  /-- One observable changes, once. Before it is met it has no coordinate. What is drawn is what the character now knows of it. -/
  | change (at_ : Obs) (before after : Option Coordinate) (drew : List Constraint) (links : List Link)
  /-- What a step turned, the first time. -/
  | learn (step : ℕ) (gradient : Turns)
deriving DecidableEq

structure Character where
  /-- A coordinate for every observable it has met. The first is itself. -/
  coordinates : Array (Option Coordinate)
  drawn : List Constraint
  links : List Link
  gradients : List (ℕ × Turns)
  /-- Its ticks, newest first. This is all the time there is. -/
  history : List Tick
deriving DecidableEq

namespace Character

def apply (c : Character) (t : Tick) : Character :=
  let c := { c with history := t :: c.history }
  match t with
  | .change p _ after drew ls =>
    { c with coordinates := c.coordinates.setIfInBounds p after, drawn := drew ++ c.drawn, links := ls ++ c.links }
  | .learn i g => { c with gradients := (i, g) :: c.gradients }

/-- Take back the last tick. -/
def back (c : Character) : Character :=
  match c.history with
  | [] => c
  | t :: h =>
    let c := { c with history := h }
    match t with
    | .change p before _ drew ls =>
      { c with coordinates := c.coordinates.setIfInBounds p before, drawn := c.drawn.drop drew.length, links := c.links.drop ls.length }
    | .learn _ _ => { c with gradients := c.gradients.tail }

/-- The before of a tick is what was there. -/
def Honest (c : Character) : Tick → Prop
  | .change p before _ _ _ => c.coordinates[p]? = some before
  | _ => True

/-- **Every tick can be taken back**: a character's memory is enough to return to any earlier state of it. -/
theorem back_apply (c : Character) (t : Tick) (h : c.Honest t) : (c.apply t).back = c := by
  cases t with
  | change p before after drew ls =>
    obtain ⟨vs, d, l, g, hist⟩ := c
    simp only [Honest] at h
    simp only [apply, back, Character.mk.injEq, List.drop_left, and_true]
    ext1
    · simp
    · rename_i i hi hi'
      rw [Array.getElem_setIfInBounds (by simpa using hi')]
      split
      · subst_vars
        rw [Array.getElem?_eq_getElem hi'] at h
        simp_all
      · rw [Array.getElem_setIfInBounds (by simpa using hi')]
        simp_all
  | learn i g => simp [apply, back]

/-- **A tick is local**: it leaves every other observable as it was. -/
theorem change_local (c : Character) (p q : Obs) (b a : Option Coordinate) (d : List Constraint) (l : List Link) (h : q ≠ p) :
    (c.apply (.change p b a d l)).coordinates[q]? = c.coordinates[q]? := by
  simp [apply, h.symm]

/-! ### What a character reads -/

def met (c : Character) (p : Obs) : Bool := (c.coordinates.getD p none).isSome

def read (c : Character) (p : Obs) : Coordinate := (c.coordinates.getD p none).getD default

/-- The constraints on `p`, all said from `p`'s end. -/
def around (c : Character) (p : Obs) : List (Rel × Obs) :=
  c.drawn.flatMap fun k ↦
    (if k.a = p then [(k.rel, k.b)] else []) ++ (if k.b = p then [(k.rel.flip, k.a)] else [])

def holds (c : Character) (k : Constraint) : Bool := decide (k.rel.Holds (c.read k.a) (c.read k.b))

/-- How many constraints do not hold. -/
def broken (c : Character) : ℕ := (c.drawn.filter (! c.holds ·)).length

/-- Nothing on `p` is broken. -/
def calm (c : Character) (p : Obs) : Bool :=
  (c.around p).all fun (r, q) ↦ decide (r.Holds (c.read p) (c.read q))

/-- How many planes it has needed. -/
def planes (c : Character) : ℕ := c.coordinates.foldl (fun m v ↦ max m (v.getD default).turns.length) 0


/-! ### The one rule by which a coordinate moves

Go where the constraints ask, no further than it must. Where scalars cannot all be met, **what is below has the last
word**. -/

/-- The scalar: down until it is under what it must be under, then up until it is over what it must be over. -/
def healScalar (c : Character) (p : Obs) : ℤ :=
  let near := c.around p
  let highs := near.filterMap fun (r, q) ↦ match r with
    | .lt => some ((c.read q).scalar - 1)
    | .eq => some (c.read q).scalar
    | _ => none
  let lows := near.filterMap fun (r, q) ↦ match r with
    | .gt => some ((c.read q).scalar + 1)
    | .eq => some (c.read q).scalar
    | _ => none
  lows.foldl max (highs.foldl min (c.read p).scalar)

/-- What the steps it has learned would make of `p`, from each place a step away. -/
def expected (c : Character) (p : Obs) : List Turns :=
  c.links.flatMap fun l ↦
    match c.gradients.find? (·.1 = l.step) with
    | none => []
    | some (_, g) => (if l.dst = p then [(c.read l.src).turns.plus g] else []) ++
        (if l.src = p then [(c.read l.dst).turns.less g] else [])

/-- Everywhere `p` might turn to: beside what it is aligned with; half a turn from what it is anti-aligned with, either way
in a plane there is, or in a plane there was not; or where a step it has learned would put it. -/
def tries (c : Character) (p : Obs) : List Turns :=
  let n := c.planes
  c.expected p ++ (c.around p).flatMap fun (r, q) ↦
    let t := (c.read q).turns
    match r with
    | .aligned => [t]
    | .anti => (List.range n).flatMap (fun k ↦ [t.plus (.only k (1 / 2)), t.less (.only k (1 / 2))]) ++
        [t.plus (.only n (1 / 2))]
    | _ => []

/-- How many of its alignments `p` would break by turning to `t`. -/
def wrong (c : Character) (p : Obs) (t : Turns) : ℕ :=
  ((c.around p).filter fun (r, q) ↦ (r = .aligned ∨ r = .anti) ∧ ¬ r.Holds ⟨0, t⟩ (c.read q)).length

/-- What is wrong with a turn, the worst first: constraints broken, steps that do not do what they did before, planes needed,
and how far it is to go. -/
def cost (c : Character) (p : Obs) (t : Turns) : List ℚ :=
  [(c.wrong p t : ℚ), (((c.expected p).filter (· ≠ t)).length : ℚ), (max t.length c.planes : ℕ),
    ((Turns.less t (c.read p).turns).map (|·|)).sum]

/-- Where nothing is broken, stay, unless its steps say otherwise. Where something is, **do not stay** if anywhere else is no
worse: a place held evenly has to give, and no direction is needed to say so. -/
def healTurns (c : Character) (p : Obs) : Turns :=
  let now := (c.read p).turns
  let w := c.wrong p now
  match (c.tries p).filter fun t ↦ t ≠ now ∧ c.wrong p t ≤ w with
  | [] => now
  | t :: ts =>
    let least := (ts.foldl (fun (best : Turns × List ℚ) t ↦
      let k := c.cost p t
      if k < best.2 then (t, k) else best) (t, c.cost p t))
    if w = 0 ∧ c.cost p now ≤ least.2 then now else least.1

def healed (c : Character) (p : Obs) : Coordinate := ⟨c.healScalar p, c.healTurns p⟩

/-! ### The ticks a character can take

Each is its own doing, and gives the character after it. Where there is nothing to do there is no tick. -/

/-- Give `p` another coordinate. -/
def give (c : Character) (p : Obs) (v : Coordinate) : Character :=
  if c.coordinates.getD p none = some v then c else c.apply (.change p (c.coordinates.getD p none) (some v) [] [])

/-- Move `p` to where its constraints ask it to be. -/
def heal (c : Character) (p : Obs) : Character := c.give p (c.healed p)

/-- Reveal a place of the graph, from one beside it that has a coordinate. In one tick it goes from none to the coordinate that
everything already revealed around it asks for, starting from the one beside it. -/
def reveal (g : Graph) (c : Character) (p beside : Obs) : Character :=
  if c.met p then c
  else
    let known (q : Obs) : Bool := q = p || c.met q
    let drew := g.laws.filter fun k ↦ (k.a = p ∨ k.b = p) ∧ known k.a ∧ known k.b
    let ls := g.links.filter fun l ↦ (l.src = p ∨ l.dst = p) ∧ known l.src ∧ known l.dst
    let started := { c with
      coordinates := c.coordinates.setIfInBounds p (some (c.read beside)), drawn := drew ++ c.drawn, links := ls ++ c.links }
    c.apply (.change p none (some (started.healed p)) drew ls)

/-- Remember what a step to or from `p` turned, if it is the first of its kind and nothing on `p` is broken. -/
def learn (c : Character) (p : Obs) : Character :=
  match c.links.find? fun l ↦ (l.src = p ∨ l.dst = p) ∧ ! (c.gradients.any (·.1 = l.step)) with
  | some l => if c.calm p then c.apply (.learn l.step ((c.read l.dst).turns.less (c.read l.src).turns)) else c
  | none => c

/-- How much is already known about a place not revealed yet: the constraints it has with places that are. -/
def surrounded (g : Graph) (c : Character) (p : Obs) : ℕ :=
  (g.laws.filter fun k ↦ (k.a = p ∧ c.met k.b) ∨ (k.b = p ∧ c.met k.a)).length

/-- **Stand on a place**, which must have a coordinate. The character's own becomes that one, and everything beside it is revealed, the
most surrounded first, so that each is computed from as much as there is. -/
def stand (g : Graph) (c : Character) (p : Obs) : Character :=
  if ! c.met p then c
  else
    let near := (g.links.filterMap fun l ↦ if l.src = p then some l.dst else if l.dst = p then some l.src else none).filter (! c.met ·)
    near.length.repeat (fun c ↦
      match (near.filter (! c.met ·)).map fun q ↦ (q, surrounded g c q) with
      | [] => c
      | q :: qs =>
        let (q, _) := qs.foldl (fun best x ↦ if best.2 < x.2 then x else best) q
        (g.links.filter fun l ↦ l.src = q ∨ l.dst = q).foldl (fun c _ ↦ c.learn q) (reveal g c q p)) (c.give 0 (c.read p))

/-- One with no history, at a place of a graph, giving it any coordinate at all. `others` is how many other characters it can come to
observe: they are numbered after the places. -/
def newborn (g : Graph) (at_ : Obs := 1) (v : Coordinate := ⟨0, []⟩) (others : ℕ := 0) : Character :=
  let none_ : Array (Option Coordinate) := Array.replicate (g.places + 1 + others) none
  ⟨(none_.setIfInBounds 0 (some v)).setIfInBounds at_ (some v), [], [], [], []⟩

end Character

/-! ### Several characters

There is no time they share. A world is the characters in it. -/

abbrev World (m : ℕ) := Fin m → Character

/-- One character's own tick. -/
def World.act {m : ℕ} (w : World m) (i : Fin m) (f : Character → Character) : World m :=
  Function.update w i (f (w i))

/-- **No tick reaches another character.** -/
theorem World.act_other {m : ℕ} (w : World m) (i j : Fin m) (f : Character → Character) (h : j ≠ i) :
    w.act i f j = w j := by
  simp [World.act, h]

/-- **Whose tick came first has no answer**: both orders give the same world. -/
theorem World.act_comm {m : ℕ} (w : World m) (i j : Fin m) (f g : Character → Character) (h : i ≠ j) :
    (w.act i f).act j g = (w.act j g).act i f := by
  simp [World.act, h, h.symm, Function.update_comm h]

end Ticks
