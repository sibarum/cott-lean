# Backlog

Every idea worth keeping, groomed on 2026-12-23. What is proved is in the [README](../README.md); tests and what would
count against an idea are in [Hypotheses](hypotheses.md) (H1 to H12). Bugs and window work belong to the application's own
`docs/TODO.md` (`distinction-graphs-gui`), and its awkward graphs are in its `docs/edge-cases.md`.

Each idea says how far it has got:

- **Proved**: in Lean, here.
- **Tested**: runs, and agrees with something worked out another way. Not proved.
- **Known**: standard mathematics or physics.
- **By hand**: worked out in conversation.
- **Hunch**: not tested at all.

## Where we are, in one page

- **A graph is constraints, and it holds still.** A value is an answer to a question put from somewhere.
- **A paradox is an undrawn distinction.** Where two values meet at one place, one is a side of a distinction that closes to
  the other. Draw it, complete it, and everything holds. `2 + 2 = 5` is `{4, 1}` closing to 5.
  *Proved* (`Undrawn.lean`), for any graph and any values. It needs only that `+` can always be completed.
- **Following the graph needs no law.** Laws are permission to simplify, and nothing is simplified. A law says two routes
  arrive at one place, so a law that fails is an undrawn distinction too, and what is missing is by how much. *Proved*
  (`Laws.lean`), for any two operations.
- **A loop is a question about one unknown.** Follow it round and it says what the unknown is, or that nothing fits and by
  how much, or that anything does. *Proved* (`Loops.lean`) for loops that use the unknown once.
- **A graph names its own controls.** What it leaves free is what there is to turn.
- **Every pair can be opened.** From that rule and a single `1` come `i`, and a click whose direction repeats every 8.

## Now

Small, and everything else stands on them.

1. **See it.** Show the revealed distinction in the window, unlike what the person drew, with a choice of door.
2. **Make joining undoable.** Joining an open place with one given 3 and parting them leaves both given 3. A system that is
   to be reversible cannot do that.

## Next

### The floor of values

Two open places are the axes, so every spot is a perspective: *what if `x` is this and `y` is that?* What is missing there
is the height of the ground.

- **The shoreline** is where nothing is missing: the cloud of everything that fits. *By hand.*
- **The slope is an exact pair**: how the height changes for one step across, and one step up. Its direction and size are
  the magnitude and orientation split of H5, and no angle is needed. *By hand.*
- **Values with two parts need colour.** What is missing then has two parts, so hue says which way and brightness how far.
  Walk a loop and count how often the colour goes round: for sums and products of one unknown, that is how many answers are
  inside. *Known* (winding numbers).
- **The floor shows two dimensions, and what is left over is a control in the hand.**
- **Use values, never the drawing.** Positions on the canvas come from the layout, and tidying it must not change the
  mathematics.
- **First graph:** `x + y = x × y`. One handle, one curve, and `x = 1` is worth walking to.

### Controls

- **How many:** hold an open place still, solve, and see what follows it. Repeat until nothing is loose. *Tested*: for sums
  alone it agrees with elimination on every random graph tried. Products have only been checked on examples.
- **What kind:** repeat its click and ask whether it comes home. A swap is a switch, `× i` a dial of 4, `+ 1` a slider.
- **The screw.** A two-part value as a spring wound on a spiral: twisting turns and grows it together, and the position is
  an exact fraction of a click. Multiplying is twisting on. Half way along, it knows which square root is meant, because it
  remembers its turns. *Known*: this is the complex logarithm. One spiral is a thin line (`three_four_off`), so reaching
  everything but zero needs the tension as well.
- **A loop that never comes home is also something to turn.** `+ 1` is the paradox in `x + 1 = x` and a click of a slider.
  Can the code of a loop choose its control? *Hunch.*

### Predict, then look

Show the rule, hide the computed values, take a guess, and then play the moves. The solver already records their order.
A finished picture with no guess before it explained nothing.

## Later

- **Motion comes from the perspective.** Take one place as the clock and read the rest against it. `x + y = 5` holds still,
  and `y` moves as `x` ticks. *Known* in physics (Page and Wootters, 1983). To find: what every choice of clock agrees on,
  since only that can be called a law.
- **The dipole.** `2 + 2 = 5 = 3 + 3` is missing `+1` and `-1`. They total nothing and do not cancel: the gap of 2 is the
  same wherever the middle is put. Put on a 2 and on a 3, both sides become `{2, 3}`. *Proved* that the gap does not depend on the middle (`dipole`). What happens with a chain
  of them, or a ring?
- **What moves.** Undrawn distinctions can sit in several places, and in a closed graph they cannot be got rid of. Physics
  has things like that. Nothing here moves them yet, so "particle" is a *hunch*.
- **The graph beyond the edge.** A given value comes from a part not revealed. A conflict demands that part, one step of
  it, so contradictions could be one thing that generates the graph on demand. The end is void and unit: if every number
  in `2 + 2 = 5` is built from one shared unit, only `unit = 0` is left. *By hand.*
- **States before values.** The cloud is of states, and values are answers. The magic square has no set of values, and
  every state of two systems satisfies it (*known*). Distinction Graphs holds values. The ledger's links hold steps with
  no values, which is nearer. Can one graph do both?
- **How much each possibility counts.** A state also weighs its possibilities, and routes can cancel. This is H11, and it is
  still what separates this from ordinary missing information.
- **Measure an algebra by its missing pieces.** Run the usual laws on an algebra without them and see what is missing:
  octonions for grouping, coupled pairs for order, unreduced pairs for sharing (H12, experiment 8). Do the missing pieces have
  a pattern? *Hunch.*
- **Two unknowns in one loop**, an unknown used twice (proof), and roots of roots. The solver follows one unknown, and writes one root at a time.
- **Agree on one file** that the Lean, the ledger and the application can all read, so that what is drawn is what was proved.

## Open questions

- `2 × 2 = 5` is missing 1 by `+`, or `5/4` by `×`. Is that one thing or two? The rule uses `+`, because nothing multiplies
  0 into 1 (`not_completes_polarize`).
- `x + x = x` and `x × 2 = x` have the same code and are different graphs. Should anything tell them apart?
- A drift can look different from elsewhere on its loop: `x + 1 = x` turned over is `1/(1/x + 1) = x`, whose code is `x²`. What
  stays the same is that nothing comes home. What part of a drift's size means something?
- A drift comes home at `1/0`, twice over (`drift_home`). Is there a reading in which that is an answer, kept to the loop, that
  does not make `1 = 0`?
- When a paradox could be put right in several places, is there a best one? Finding the fewest corrections in a large graph
  can take too long, so none is promised.
- A choice of signs that no longer matters once the missing distinction is drawn: is it a choice, or only looks like one?

## The cycles of a click

Directions repeat, for a click by `×` with one root in it, after 1, 2, 3, 4, 6, 8 or 12 steps, or never. *Known*, and the
application finds each one with whole numbers alone.

| click | the same value after | the same direction after |
|---|---|---|
| `-1` | 2 | 2 |
| `i` | 4 | 4 |
| `(1 + i√3)/2` | 6 | 6 |
| `1 + i`, the pair `1/1` | never: 16 times larger | 8 (`spiral_sameWay`, *proved*) |
| `3 + i√3` | never | 12 |
| `4 + 3i`, the pair `3/4` | never | never (`three_four_never_back`, *proved*) |

The 8 needs nothing but a unit: open a pair that closes to `1 + 1` both ways, and use a side as the click. Two of those
clicks are `2i`, so 8 is the foundation's 4 with a stop half way between. As whole numbers it is
`(x, y) → (-2y, x + 2y)`.

## Ruled out, and why

- **Codes as numbers.** If `x + 1 = x` were a value with the usual rules, `1 = 0`. As fractions, `1/0 + 2/0` is `0/0` and both
  are lost. The code belongs to the loop, and the graph is kept.
- **A correction as a thing in the graph.** It is worked out each time, so there is nothing to undo.
- **One counter for the whole graph.** A `+1` here and a `-1` there would hide each other.
- **A paradox that fades by itself.** It goes when it is settled or the graph changes. Otherwise the graph would look sound
  when it is not.
- **A catalogue of controls designed in advance.** That is hardcoding.
- **"Partition graph algebra" as a name.** Partition algebras are an established subject. *Distinction graphs* is in use;
  search properly before publishing it, and expect readers to think of Spencer-Brown's *Laws of Form*.
