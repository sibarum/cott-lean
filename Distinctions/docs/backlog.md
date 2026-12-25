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
- **To go back, keep what the move forgot.** A `+` forgets one side, a square forgets which of two, a turn forgets how many times
  round, and `× 0` forgets everything. Keep just that and the move can be undone. It looks to be the same thing as the
  control: what is forgotten going one way is what is free going the other. *Known* for computing that can be undone
  (Landauer, Bennett); the match with controls is *by hand*.
- **A loop is a question about one unknown.** Follow it round and it says what the unknown is, or that nothing fits and by
  how much, or that anything does. *Proved* (`Loops.lean`) for loops that use the unknown once.
- **A graph names its own controls.** What it leaves free is what there is to turn.
- **Every pair can be opened.** From that rule and a single `1` come `i`, and a click whose direction repeats every 8.

## Now

Small, and everything else stands on them.

1. **See it.** Show the revealed distinction in the window, unlike what the person drew, with a choice of door.
2. **Add `^` to the application.** The node is proved (`PowerNode.lean`): its sides are a base and a count, so completing is a root
   or a logarithm. Needed there: sides that are told apart, values such as `2^(1/3)` kept exactly (`Counts` in `cott-ledger`
   compares products of such powers with nothing factored), and "beyond this reading" for the rest.
3. **Make joining undoable.** Joining an open place with one given 3 and parting them leaves both given 3. A system that is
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
  inside. *Known* (winding numbers), and *proved* for one polynomial (`Around.lean`), by signs and halving alone.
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

### Residues that count, owe and travel

One idea in five steps, from 2026-12-23. The first is nearly proved. The rest is not.

- **Two residues, and both are counts.** `0 + 0 + 0` counts zeros and `1 · 1 · 1` counts ones. If each zero is a `1 - 1`, then
  `7 - 7` is seven zeros, so the count *is* the residue of differences (`Diff.residue`). `^` turns zeros into ones and keeps the
  count: `b^(0+0+0) = b^0 · b^0 · b^0`. A bare zero counts none, which is why `x × 0` loses `x` and `x × (1 - 1)` does not
  (`times_bare`, `times_nothing`). **Ones come in kinds:** `7/7` and `5/5` are both one 1, so they need a counter for each prime,
  and `6/6` is one 2 and one 3. Repeating a bare one still loses its count. *By hand*, on top of `Residue.lean`. To prove: `^` keeps
  the count, and the list of ones rebuilds the residue. An address with one base for each prime on the README's open list
  looks like the same thing.
- **A count below zero is a debt.** `0(3)` is three distinctions drawn and folded away, and `0(-3)` is three owed. `1/2` with a residue
  of one 2 is `2/4`, and with minus one 2 it is `½ / 1`, waiting for a 2. An undrawn distinction and the ephemeral `+1` look like the
  same thing (*hunch*). **Trouble:** `0(3)` meeting `0(-3)` leaves `0(0)`. If one undoes the other, nothing is lost. If they came from
  different places, their meeting was a cancelling too, with a residue one level up. What tells the two apart, and does it end?
- **Forgetting a residue is where heat would be paid.** *Known* (Landauer, Bennett) for computing. Whole residues with a
  counter for each prime are the states of the **primon gas**, where a prime `p` has energy `log p` and the partition function is
  the zeta function. *Known* (Julia, Spector). They resemble phonons: whole counts, in modes, made and absorbed. Nothing in
  the graph chose `log p` as an energy, and a debt is not a state of that gas.
- **They move as guesses.** A node that cannot balance supposes what it needs and hands the debt to a neighbour. In
  `2 + 2 = 5 = 3 + 3` one side is owed 1 and the other has 1 to spare, so the guess made at one end is made good at the other.
  Looked at in order it runs backwards, but the graph has no order: the correction always fitted, or, where several fit, a later
  measurement settles which. *By hand.* A close relation, *known*, is the dollar game on a graph (Baker and Norine): lend or
  borrow with all neighbours at once, and if the total is at least the number of independent loops, all debt can be cleared.
- **They follow a gradient, or they circle.** With several neighbours a debt splits, more going where it is steeper. On a triangle with
  1 spare at one corner and 1 owed at another, `2/3` goes straight and `1/3` the long way, all exact fractions. On plain links
  every flow is a gradient part and a loop part, in one way only. *Known* (discrete Hodge decomposition). The first is like
  electric lines, from spare to owed, and `2 + 2 = 5 = 3 + 3` is one. The second is like magnetic lines, which only close, and a
  drift would be one (*hunch*).
  - *Not worked out:* our links are not all plain. A sum can turn a debt's sign, and a product rescales it.
  - *A clash with what is below:* one counter for the whole graph was ruled out, because `+1` here and `-1` there hide each other.
    `dipole` says the same: they total nothing and the gap stays. So a debt that is settled has moved a 1, turning both sides into
    `{2, 3}`, and that move has to be kept, or settling is forgetting.
  - *Not decided:* does a debt divide, or does it go in whole pieces, as in the dollar game? See below for the price
    of whole pieces.
  - **Built** for plain links (`Debts` in `cott-ledger`), and *tested* on random graphs. `2 + 2 = 5 = 3 + 3`, if a plain link joins its debts, only settles, and a drift only
    circles. A total that is not nothing does neither: it stays, and would need the edge of what is revealed.
  - *Found:* **going in one piece costs a circling part.** Send the 1 straight across the triangle, and that is the gradient flow with
    `1/3` going round. The sizes add as squares, `1 = 2/3 + 1/3`, since the two parts are perpendicular: the right angle below, again.
    So all the ways to settle one set of debts differ only by what circles, and that is where the choice is.
  - *Found:* neighbours are enough. If each link carries a fixed share of the difference between its ends, over and over, the total
    closes in on the gradient flow, and no step circles. The rule was put in by hand, so this is a way to move and not yet a reason.
  - **Links that flip a sign**: *built*, and *tested* on random graphs. A loop with an odd number of flips changes what can settle.
    - *In halves, every debt there settles*, with no partner. A lone 1 sends a half round, which comes home as minus a half.
      The liar, `x = 1 - x`, is one such loop with a 1 in it, and has the same half as its answer.
    - *In wholes, only odd or even is left.* A whole amount through a flip changes the total by twice as much, so a 2 settles
      and a 1 never does. Flips that are not on such a loop change nothing but the signs used to count.
    - *A whole 1 that keeps going round needs a counter.* Home tells only odd from even, and the flow of two rounds is
      nothing. So the sign is the value, and the number of rounds is the residue. A drift shows its count in the value, and
      this hides it. `1^n` loses its count in the same way (*hunch*: the same counter would hold it).
  - **Links that multiply by any fraction**: *built*, and *tested* against the ledger. On a loop that multiplies by `g`, sending
    `1/(1 - g)` settles a lone 1, and that is the answer to `x = 1 + g·x`. So one formula holds them all:

    | loop | chased for ever | what settles it |
    |---|---|---|
    | halves | `1 + 1/2 + 1/4 + …` | `2` |
    | doubles | `1 + 2 + 4 + …` | `-1`: borrow instead of sending |
    | flips, the liar | `1 - 1 + 1 - …` | `1/2` |
    | changes nothing, a drift | `1 + 1 + 1 + …`, the counter | `1/0`: nothing |

    The chase and the answer are tied exactly: what has been sent, less the answer, is `g` to the rounds, times the same
    amount for all rounds. *Known* (the geometric series); reading the four as one kind of loop is ours. On any graph, a debt can be
    stuck only where every loop comes home unchanged, and which part is stuck is then one number for each connected part.
    - *The neighbours' rule finds the borrowing*, though chasing forwards runs away.
    - *In whole amounts*, a loop by a whole `g` keeps the remainder by `1 - g`: nothing for 2, odd or even for -1 and for 3. *By hand.*
    - A link by `0` is refused, since it forgets.
  - **A graph that makes its own links**: *built* (`DebtGraph` in `cott-ledger`) and *tested*. The *places* are the links and the closings
    are what they join, since only a change at a place can change a debt.
    - *Debts meet at `×`.* In `3 × 4` give both sides 1, and 8 lands: 4, 3, and a corner of `1 × 1`. At `+` they pass through
      each other. One after the other there is no corner, but the second finds the road changed: 4 then 4, or 3 then 5. So
      the total does not depend on the order, and the shares do.
    - *A root is a debt that shrinks and never clears.* `x × x = 2` from 1 goes `3/2`, `17/12`, `577/408`, and each round leaves
      only its own corner. *Known* (Newton). `x × x = -1` never gets nearer than 1 in fractions: the pair has to be opened.
    - *The dipole is held by its sides.* The first model joined the two debts of `2 + 2 = 5 = 3 + 3` by a plain link, put in by hand.
      The graph's own link is the 5, and moving it changes both debts the same way. So the gap of 2 stays, as `dipole` says, until
      the sides may change. In fractions all four then become `5/2`; in wholes, both pairs become `{2, 3}`.
    - *Links by 0 happen.* At `x = 0` in `x × x = -1` no small change helps, and the debt is stuck there though not elsewhere.
    - The rule for a round is still put in by hand: the smallest change that leaves least stuck.
  - **Proved** (2026-12-25, `Debts.lean`, `DebtsNear.lean`, `DebtGraph.lean`): what can settle, in fractions and in whole amounts; the one
    formula for a loop; the split, links that flip or multiply included; that neighbours are enough; corners; and that a root of
    `2` never clears. *Found:* fractions and whole amounts are one theorem. What loops change is an ideal, and a debt settles exactly when its total is in it.
    Not proved: links by a whole number that cannot be undone, such as `3`, and that the round in `DebtGraph` is the smallest change.
  - **Next:** show debts and rounds in the application, and see whether a debt passed round finds the controls (`Controls`): what
    circles changes places and no debt, which is what a control does. *Hunch.*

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
  has things like that. A way for them to move is under *Residues that count, owe and travel*. "Particle" is still a *hunch*.
- **Debts and error-correcting codes.** Asked on 2026-12-23. A debt says that something is wrong and not what, which is what a code calls
  a failed check, or syndrome. Codes are *known*; the match is *by hand*, and nothing of it is built. The nearest is the toric code
  (Kitaev), with a qubit on each link of a grid drawn on a torus.
  - *What matches.* One owed and one to spare are the two ends of a chain of errors, which shows nowhere else. Settling is decoding.
    Two ways to settle differ only by what circles, as two corrections do. A flip loop, in whole amounts, keeps only odd or even.
  - *A small code is here already.* The entries of `Bank.lean` total nothing, so one that is lost can be worked out from the rest
    (`rest_eq_neg`, *proved*). That is a single parity check: it mends one loss, if it is known where.
  - *The magic square is not a code.* It is made of the same signs and Pauli operators as most quantum codes, but a code needs
    all its checks to hold together, and the square's `-1` can be moved and never removed.
  - *What is missing.* A rule for which loops do not matter: with checks at places alone the code is an ordinary one, not a quantum one.
    Then superposition, two kinds of check that do not disturb each other, and how many errors it survives.
  - **First test:** `Debts` on a small torus, in odd and even, with loops round single squares made harmless. Two independent
    loops should be left, one for each way round, and those are the toric code's two stored qubits. Is what circles where the
    information lives? *Hunch.*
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
- **A right angle is a law that holds.** `(a + b)² = a² + b²` is off by `ab + ba`, kept in that order. Writing it as `2ab` already uses a
  law. What it is sorts pairs: *Known* (Clifford algebra); reading it as a missing distinction is *by hand*.

  | `ab + ba` | the pair |
  |---|---|
  | `0` | perpendicular, as the quaternion units `i` and `j` are (`quaternion_anticommute`), and the law is Pythagoras |
  | `1`, with both squares `0` | the null pair of H3 (`fermion_iff`): `(a + b)² = 1`, though `a² + b² = 0` |
  | `2ab` | values that commute, so ordinary numbers are off by nothing only when one of them is `0` |

  So the third rule of the null pair says that what is missing between two nothings is the unit. To do: state it in Lean with
  `Laws.lean`, and see whether the other recipes in `Couplings.lean` read as well this way.
- **Spacetime from three foundations.** Two coupled by `0` and one that commutes give one time and three of space, and events are
  what does not depend on which side is which. *Proved* (`Minkowski.lean`), and *known* as the biquaternions. Two things are
  still chosen: which pairs commute, and that the mirror reads backwards as well as exchanging sides. Does the graph pick
  either? Fermions and light rays should be next: a null event is one whose form is `0`.
- **`x ^ 0 = x/x`, not divided out.** `7^0` is `7/7`: the direction `1/1` with the scale `7`, so the base is kept. It is `x - x = 0·x`
  one level up. Then `0^0` is `0/0`, and `x^0 · y^0 = (xy)^0` holds as pairs. `x^0 · x^0` is `x²/x²`, which fits only if the count is
  kept as well: `0` as `1 - 1`, and `0 + 0` as `2 - 2`. So let a count be an unreduced difference, with `x^(a - b) = x^a / x^b`.
  `1^x` is `1/1` whatever `x` is, so its count is still lost; see *Residues that count, owe and travel*. The rest is
  *proved* (`Residue.lean`), but for `0/0`.
- **`0 ^ (0/0)`**, which broke an earlier algebra. It does not break this one, and it says what more to keep: beside the count of
  zeros that were *added*, the count of zeros that were *multiplied*. So a number as written is `n · 0^k`, and that is the pair
  `Z(p, q) = p·0^q` again, found from the other side. *Proved* (`ZeroPower.lean`).
- **In a value, `x - x` erases**, and the residue remembers. So `+` is safe: values are plain numbers, a zero that counts belongs to the
  residue, and the residue is a list by how many zeros were multiplied. *Proved* (`Erasing.lean`). It also showed that a
  cancelling carried out keeps more than one written down: `x - x` as written forgets the sign of `x`. Together with
  fractions, where a count of zeros may be below `0`: *proved* (`Memory.lean`). Values that cancel leave one zero, and
  zeros that cancel stay, so `0 - 0` is `0` (user, 2026-12-25). The order of cancelling changes what is remembered and never the value. Read in
  `cott-ledger` since 2026-12-25 (`Residues`, `LedgerMemory.lean`). Left to do: the root of a memory, for opened pairs, and what cancels by `*`.
- **Ones that count** (user, 2026-12-25). `0` and `1` are both units, by `0^0 = 1` and `0^1 = 0`. So `1 * 1 = 0^(0+0) = 0^(2·0)`, and `1^n` is `0^(n·0)`.
  *Built* (`Residues` in `cott-ledger`), *proved* in two halves (`LedgerMemory.lean` for zeros, `Ones.lean` for ones).
  - *An identity taken from itself comes back exactly*: `0 - 0 = 0`, for any amount `x·0 - x·0 = x·0` (`zeros_stay`), and `1/1 = 1`.
  - *Ones that cancel*: `1^m - 1^n = 0^(m/n)`, so `1*1 - 1` is `0^2`.
  - *Each step is finished before the next*, and dividing takes ones out one at a time but never the last. So `1/1^2` is `1` before anything is taken
    from it, no count falls below one, and the ratio always gives the value `0`. A finished step is not run backwards: were `1^-1` and `1` the same,
    `-1·0` would be `1·0`, and `-1` would be `1`.
  - *Ours, to be checked with the user:* every typed number has one `1`, since `2` is `1 + 1`, so `2 * 3` is `6` with two. Different counts stay apart in a sum,
    which stands as one number with one `1` where it cancels or divides.
  - *Ones owed*: a division remembers how many ones it asked for and did not find, and multiplying pays them. Nothing else sees it: what owes stands as `1`.
    `1/1` owes nothing, so `1/1^2` owes one, and one pair of counts is still mixed up, `1/1` and `1^2/1`. Done one at a time, `(1/1)/1` owes nothing.
  - *Zeros keep their ones* (user, 2026-12-25). A typed `0` has none, and neither has `1 - 1`, which is still exactly `0`. So `5 * 0` has a one and `5 - 5` has
    none, and `2 * 0` is no longer the same as `0 + 0`: they have the same amounts. A number still goes through a closing in amounts, and not in ones.
- **How much is still forgotten** (*measured*, 2026-12-25). For 3170 left sides made in up to two rounds of steps from `-2` to `3`, and 62 right sides: given the
  result and the right side, how often is the left side known, memory and all? Its *value* always was.

  | step | left side known | bits forgotten | with values alone | what is forgotten |
  |---|---|---|---|---|
  | `+`, `-` | 98.4% | 0.02 | 7.1 | zeros that cancel stay; mixed counts standing as one |
  | `*` | 98.3% | 0.02 | 7.9 | counts of none and one, where a value comes out |
  | `/` | 83.2% | 0.26 | 8.1 | the same: `1/1` is `1^2/1`, and `0/0` is `(1 * 0)/0` |

  Before, `*` was 85.1% and `/` 60.1%, and before ones were owed `/` was 49.6%, with fewer left sides, since fewer could be told apart. Dividing did not end
  for 17% of these pairs, and is not in its row. On random ledgers 2.9% of entries were not settled, all for that. What `/` still forgets is the price of
  `1/1 = 1`. *To do:* quotients that do not end. *Not measured:* opened pairs and loops, which are not read, and `7/7`, whose right side is known here.
- **Carry a residue instead of the pair.** `7/7` is the value `1` with the residue `7`: the lowest terms, and what was divided out.
  For any pair but `0/0` that is the same information. Under `×` the values multiply, and so do the residues, times whatever
  newly cancels: `2/3 · 3/2` is `1` with `6`. The residue can stay an unmultiplied list, and nobody has to read it. While the
  graph is there it need not be stored at all, since the graph has it. So it is what is paid for folding a graph away. It
  undoes a cancelling, not a whole product: `6` does not say `2/3 · 3/2` rather than `6^0`. *Proved* (`Residue.lean`), but for the
  part about folding. To do: use it for folding and for joining and parting in the application.
- **Let a loop be a value.** For what no move opens, keep the loop itself and name the place by it. `^` covers roots and
  logarithms and not every loop: `x⁵ - x - 1 = 0` needs this. *Proved* that it is safe, for any degree (`Kept.lean`),
  and with division inside (`Divided.lean`). Not built.
- **When does a set of joints click?** Couple `a` and `b` by `1`, let `c` commute with `a`, and couple `c` to `b` by `0`: each joint is
  allowed, and together they give `c = -c`. Guess: what `c` does to `a` and `b` must do nothing to what they close to. *By hand.*
- **Two unknowns in one loop**, an unknown used twice (proof), and roots of roots. The solver follows one unknown, and writes one root at a time.
- **An automaton that refines the Mandelbrot set.** Asked on 2026-12-23. The rule is `z → z² + c` from `0`, and the question is for
  which `c` it stays bounded. `c` is the one open place and has two parts, so it fills a floor of values by itself.
  - **The two largest regions are single distinctions.** `z = z² + c` is the pair `{z, 1 - z}` closing to `1` by `+` and `c` by `×`, and
    the main region is where one side is smaller than `1/2`. A cycle of two closes to `-1` by `+` and `c + 1` by `×`, and its disc is where
    that product is smaller than `1/4`. The regions are *known*; reading them as distinctions is *by hand*. Longer cycles soon need
    the loop itself as the value, as above.
  - **The cells** are squares of `c`, each *open*, *out* (every orbit from it provably passes size 2) or *in* (all of it provably
    settles into an attracting cycle). An open cell splits into four. A mark never changes, so the order of updates cannot
    change the marks. This is H4.
  - **What neighbours add.** A closed ring of *in* cells fills with *in*, since the set has no holes. A ring of *out* cells that does not
    go round `0` fills with *out*, since the set is connected. *Known* (Douady and Hubbard). A cell can also hand its cycle to a
    neighbour as a guess to correct, a debt that shrinks each round.
  - **What it keeps.** Squaring forgets a sign, so going back costs one bit a step, and those bits record the orbit's path.
  - **What it costs.** The boundary has dimension 2 (*known*, Shishikura), so open cells may grow nearly fourfold at each split. Whether
    every inside point has an attracting cycle is a famous open problem, so *open* must never be drawn as *in*. Exact digits double
    at each step, so cells need bounds rounded outwards. That is measurement, but the marks are still proofs.
  - **Test:** run it with escape and cycles only, then with the neighbours' rules. No mark may be contradicted, and cells should settle
    sooner. *Against it:* if neighbours save no work, it is ordinary subdivision and not an automaton. Refining with proofs has
    been done for Julia sets (*known*, de Figueiredo and others). What may be new is the reading, and the guesses handed on.
- **Agree on one file** that the Lean, the ledger and the application can all read, so that what is drawn is what was proved.

## Open questions

- `2 × 2 = 5` is missing 1 by `+`, or `5/4` by `×`. Is that one thing or two? The rule uses `+`, because nothing multiplies
  0 into 1 (`not_completes_polarize`).
- `x + x = x` and `x × 2 = x` have the same code and are different graphs. Should anything tell them apart?
- A drift can look different from elsewhere on its loop: `x + 1 = x` turned over is `1/(1/x + 1) = x`, whose code is `x²`. What
  stays the same is that nothing comes home. What part of a drift's size means something?
- `x + 1 = x` and `x + 2 = x` both come home only at `1/0`. The path tells them apart, and simplifying loses it. Is keeping the path
  enough, or should the `1` and the `2` be part of what is said at `1/0`?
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
