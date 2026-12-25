# Ticks

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid out.

## Question

Can a distinction graph be something that *settles*, a little at a time, and not a set of constraints solved at once? Coordinates
belong to a **character** and to nobody else, and they change only by that character's own **ticks**. The first test is a grid, built as a graph like any other lattice.

## Status

Last change 2026-12-24. A prototype. **The lattice to build on is face-centred cubic** (`fcc`). From any one coordinate, square, triangular, hexagonal, cubic and face-centred cubic lattices fill with valid ones, on every walk tried.

### The model (`Character.lean`)

| idea | here |
|---|---|
| graph | the world: which places there are, what is a step from what, and the constraints. It has no coordinates, and no character changes it |
| observable | a number that names a place or a character, and says nothing about it |
| coordinate | what a character gives an observable: a scalar, and turns in as many planes as it has needed. Whole turns count |
| constraint | `<`, `>`, `=`, aligned (under half a turn apart in every plane), anti-aligned (half a turn apart in one plane at least, and no further in any). None names a plane or a direction |
| character | the coordinates it gives, what it knows of the graph, what its steps turned, and its history. Observable 0 is itself, and another character is one more observable |
| tick | one observable changes once, or a step is learned. It keeps its before and after |

**Coordinates never decide which places are one.** Two places are two because the graph has two. An earlier version let a character take two places with one coordinate for the same place;
that is gone.

**How a coordinate moves** (`heal`): one place looks at its own constraints, as they were before the tick, and goes where they ask, no further than it must.
A place held evenly between broken constraints does not stay.

**How a place is revealed** (`reveal`, `stand`): nothing is chosen at random. The place a character stands on always has a coordinate. Standing there reveals every place beside it, the most
surrounded first. In one tick a place goes from no coordinate to the one asked for by everything already revealed around it.

**Directions emerge.** A new plane has no direction until something turns in it, and the first turn is what `+` means there. What a step turned the
first time is its **gradient**, and the same step taken back is the negative.

**Planes emerge.** All places begin with none. One is added where half a turn's spacing cannot be had, at least cost, in those there are.

### Proved

- **How many planes it takes** (`fits_iff`). Places fit in `k` planes, with all that must be half a turn apart being so, exactly when they can be sorted
  into `2 ^ k` sorts with no two of one sort apart. A triangle needs two planes (`triangle_needs_two`, `triangle_fits`). Four mutually
  apart fit in the same two, and five need a third (`five_need_three`).
- **The second plane is an orthogonal one** (`half_turns`). In space, half turns about two axes at right angles differ by the half turn about the third.
- **There is no preferred way round** (`mirror`): with every turn reversed, the same constraints hold.
- **What holds round one place holds round every place** (`holds_everywhere`), where a step makes the same change wherever it is taken, whatever coordinate the seed had.
- **Along a line, differences are in proportion** (`spot_line`, `spot_between`), in the same case.
- **Scalars arrive** (`settles`), without `=`: if nothing is below itself, every order holds after as many rounds as the graph has levels, from any
  coordinates. At rest is solved (`rest_iff`). A loop `a < b < c < a` never rests (`loop_never_rests`). `heal_moved` says the tick the program takes is the one meant.
- **Ticks have no order between characters** (`World.act_comm`), reach nobody else (`World.act_other`), and can all be taken back (`back_apply`).

### Does a lattice always fill, from one random coordinate?

**Yes, for all of these but one thing in 4D, and nothing had to be repaired.** The only thing at random is the first coordinate. A constraint once broken would stay broken and be counted.

| lattice | every short walk from the middle | starting from every place | every order of looking round |
|---|---|---|---|
| square | 1024 walks of 5 | 25 | 4 |
| triangular | 216 of 3 | 19 | 12 |
| hexagonal | 713 of 6 | 26 | 12 |
| cubic | 216 of 3 | 25 | 12 |
| face-centred cubic | 144 of 2 | 13 and 55 | 1440 |
| 4D | 64 of 2 | 41 | 48 |

None ever broke a constraint. On every walk each place got the same coordinate, whichever way it was come to. From every start, two quite different ways of going round everything gave the same coordinates.

Two things had to be right first:

- **Reveal the most surrounded place next.** In a fixed order instead, 354 of the 1440 orders broke something in the face-centred lattice: a place was given a coordinate before the ones between it and the rest.
- **Say all the right angles.** In a cubic lattice a step on and a step *back* along another axis are at right angles too. Without that nothing broke, but from 3 of 25 starts the two ways of going round gave different coordinates.

### Why face-centred cubic and not cubic

In the face-centred lattice, places beside one another close into triangles, so it needs nothing said but between neighbours, and it finds its two planes, and so its three dimensions, by itself. In a cubic lattice nothing beside a place is beside anything
else that is. Told only about neighbours, it uses one plane, and different places get the same coordinate (59 pairs of 63 places). It needs its right angles said as well.

### Dimensions

Up to three, each place has a coordinate of its own. In 4D and 5D nothing is broken, but some places share one (36 pairs of 41 places in 4D). `k` planes have room for `2 ^ k` places all apart, so the fourth step fits in the two planes there are (`frugal`), and
with fewer planes than anti-aligned steps some must share (`some_alike`). They are still different places: the graph says which there are.

### Distance (`Distance.lean`)

**In the face-centred cubic lattice, true distance follows from one statement: every step is as long as every other.**

- **It is enough** (`fcc_length`, proved). A squared length is six numbers, and the lattice has six steps, each with its reverse. Making them equal settles all six numbers, and the angles
  with them. Nobody says what is at right angles.
- **It is ordinary distance in space** (`fcc_is_space`, proved).
- **In a cubic lattice it is not enough** (`cubic_open`, proved): three steps leave three angles unsaid.
- **A character can work it out from two coordinates** (`distance2`), and what it found its first three steps to change. *Run*: from each of 13 and 55 starts, with a random first coordinate, all 78 and
  1485 pairs of places had the right distance, in every direction. Characters that agree on no coordinate agree on every distance.

The equal length is said in `distance2`, and is not one of the five constraints. The formula for it is written there for this lattice, and is not found by the character.

In any lattice, along one line differences are exactly in proportion (`spot_line`) wherever a step makes the same change everywhere. That was so from every start in the square, triangular, cubic
and face-centred lattices, from 24 of 26 in the hexagonal one, and from 14 of 41 in 4D. From order alone there is no distance: any stretching that keeps order is as good (`solved_relabel`).

### Open

- **Where equal length should be said.** It could be a sixth constraint, or something a character finds by walking.
- **Four dimensions and more**, where places share coordinates and steps are not the same everywhere.
- The walks are short and the lattices small, and no proof says that revealing always works. `holds_everywhere` says that it can.
- **Scalars still have a bias.** Caught between what is below and what is above, *up wins*. It never comes up in filling these lattices. The proof that scalars arrive uses it, and it is why the loop climbs and does not fall.
- Angles are turns. Slopes are not here yet.
- A tick changes one observable. A wider one, changing several from the same before, is not tried.
- How one character first finds another is not said: it is put at a place both know.

## From CottLean

Nothing is imported. Where it departs from [`Distinctions`](../Distinctions/README.md): there a graph is still and a value answers a question put from
somewhere; here a coordinate is a state that a character has now. `+` and `×` are not here yet.

## Files

| file | what is in it |
|---|---|
| `Character.lean` | the graph, coordinates, constraints, characters, ticks, the rule, several characters |
| `Settling.lean` | when scalars come to rest, and that it is solved |
| `Planes.lean` | how many planes are needed, and that neither way round is preferred |
| `Filling.lean` | filling from one point, when places have coordinates of their own, and distance along a line |
| `Distance.lean` | distance from equal steps |
| `Runs.lean` | the lattices, walking them, and small cases, checked when built |
| `Study.lean` | the measurements above; not in the library |

## Building

`lake build Ticks`, and `lake env lean Ticks/Study.lean` for the measurements.
