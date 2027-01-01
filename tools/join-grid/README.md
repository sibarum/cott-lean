# Grids of joins

What is left behind when many ports are joined at once. **These are programs, not proofs.** The four ways to join and their odds are proved in
[`ClosingOdds.lean`](../../Distinctions/ClosingOdds.lean) and [`LeftBehind.lean`](../../Distinctions/LeftBehind.lean).

Every node is a `×` with three ports, and every port is joined to one of another node. Ports hold real numbers, and the pattern of ways that occurs is given by its share of the squares.

## Without turns (`JoinGrid.py`, [results](results.txt), [picture](join-grid.png))

* **Crossed mirrors form lines that close**, walls between two sides. **Mirrors are points**, and their number is even. An opposite is both. Every pattern that keeps to this is equally likely, and no other occurs.
* That matches every pattern on four small graphs, up to 262,144 each. The larger grids use it as a rule.
* **Who joins whom makes no difference** to how alike neighbouring joins are: a hexagon grid, partners at random, and a graph grown node by node.
* With every `×` turned by an eighth, the crossed mirrors and the mirrors would trade places.

## With the same turn `t` in every link (`Ends.py`, [results](ends-results.txt))

* **Lines can end.** Each node of one of the two sorts does nothing or flips one of its three joins, each with odds `p = cos² t sin² t`. A flip puts an end into the two hexagons beside the join, or takes one away. This matches every
  pattern on a small graph.
* **Ends form in neighbouring pairs**, so their number is even. Beyond the nearest hexagons they are independent.
* **Only the ends count, not the lines.** For something of the mirror kind two routes differ by `−1` exactly when an odd number of ends lies between them, if it goes by the ways in which the joins closed and not through the links as well
  (see `LoneEighth.py` below).
* **There is a tipping point near `t = 0.25`.** Below it the ends alone tell how the lines go round the whole grid, and better so on a larger grid. Above it they do not. Its exact place depends on the method, which takes the shortest
  lines.

## Odds for the turn, by counting (`TurnOdds.py`, `TurnOddsCheck.py`, `MixedGrid.py`, [results](turn-odds-results.txt))

A link that turns by `1` in `k` is `+ × +` with whole numbers in it. Each number is a tree of `+` and `×` over the units `0` and `1`. Count every graph once, as it is written.

* **About 91% turn by a quarter (`k = 0`), 9% by an eighth (`k = 1`), and 0.1% by less.** This hardly depends on the size, and no number is chosen. The counts match graphs written out one by one, up to 6 units.
* It takes both units. With `1` alone the typical turn changes with the size.
* `a + b = b + a` changes little. Other shares of `+` and `×`, or of `0` and `1`, change it much: from 0.1% to 61% for the eighth, in the cases tried. Constraints that do nothing have to count.
* **On the hexagon grid** those odds put an end into about 21% of the hexagons, if a quarter turn is the usual state of every link.

**These odds belong to that one form**, as the next count shows.

## Every link without loops (`AllLinks.py`, [results](all-links-results.txt))

`python tools/join-grid/AllLinks.py whole|all <size>` counts links of any length, with trees hanging off them. `all` uses `+` and `×` in every direction, so it also subtracts and divides, and leaves out no link without loops. `whole` keeps
to whole numbers. Both match links written out in full, up to 5 units.

* **About 40% of the links keep opposites** (`all`, 16 units). Of those, 49% do nothing, 32% are a mirror, 10% a crossed mirror, 8% an opposite, and 0.09% turn by an eighth. Other turns almost never occur.
* These shares move by about 0.1 points or less per unit at the end. Those of `whole` had not settled at 15 units: eighths were at 2% and rising.
* One link at a time, about 19% of the links move a line, which would put an end into about 47% of the hexagons, where half is the most. That reads only the ways in which the joins close, and not what the links hold. The next count has both.

## Whole grids (`WholeGrids.py`, [results](whole-grids-results.txt))

Every link is one of the four ways. An end is a hexagon with an odd number of crossed links (crossed mirrors and opposites) round it.

* **Counting the values that fit changes little.** They fit whenever the number of mirrors is even. Loops that do not cancel cost one free number in all, however many there are. About 46% of the hexagons get an end, for four ways to weigh
  the values.
* **Weighted by the square of its number, a grid with an end weighs exactly 0.** Each node takes one of two sides, a crossed link needs different ones, and round such a loop that is impossible. This matches every pattern on three small graphs, and is proved for every graph in
  [`HiddenTurns.lean`](../../Distinctions/HiddenTurns.lean).
* With joins free to close in any way, link and way together cancel round every loop. So the 47% are not real defects.
* **Eighths survive**, because both sides are allowed across them, at a cost of about a half. They are 0.06% of the links and beside 0.37% of the hexagons. With the shares of `whole`, which have not settled, it is about 12% of the hexagons.

**Put in by hand:** that a finished grid is weighted by the square of its number, as if every join had closed as "same".

**Not done:** links with loops in them, and the links that do not keep opposites, which are left out without a reason from the theory.

## Where a turn sits (`HiddenTurns.py`, [results](hidden-turns-results.txt))

All joins have closed as "same", and some ports stay open.

* **Open ports cannot find a turn**, as long as the other links join all the nodes. Checked for one, two and three turns on a patch of three hexagons, and proved in `HiddenTurns.lean`.
* **A line of eighths across the grid shows.** An odd number acts as one eighth, and an even number lets nothing across.
* **Over many grids, two eighths are more often close together**: 12% above chance on neighbouring links, under 1% at four links apart. This comes from the shares of the links around them.

## One turned link, joins that close freely (`LoneEighth.py`, [results](lone-eighth-results.txt))

All other links hold nothing. Every pattern on three small graphs.

* **With odds `sin² t` the ways show exactly which link holds the turn**: the loops that do not cancel are those through it. Otherwise they show nothing about its place. For an eighth that is half the time.
* **Two routes for something of the mirror kind never differ if it goes through the links and the ways.** If it goes by the ways alone, they differ by `−1` when the turned link is on a route and has left a mark.
* **A decay by two such routes** then splits: half the atoms go as usual, half hardly at all. Reading the ways only tells which are which.

**Put in by hand:** that the light goes by the ways (see the next part), that the ways stay as they are during the decay, the two pulls, and the place of the turn.

## What light meets at a join (`Crossing.py`, [results](crossing-results.txt))

Four joined nodes with every port kept. The light meets ports one at a time with the filter's step, on one of its two routes, before or after the joins close.

* **Both ports where the join is made:** it gets `−1` exactly when there is a mark, before or after.
* **The whole link, with its turn:** nothing if it comes before. If it comes after, the routes cancel in a share `(1 − cos² 2t)/2` of cases, whether there is a mark or not.
* **One port of each join:** its routes never interfere, turn or no turn.
* **A decay in a finished graph** splits also if the light meets the whole link. For an eighth it is the same curve as by the ways.

**Put in by hand:** that the light meets both ports, that nothing else records its route (see the next part), and that joined ports stay in the way in which they closed.

## Where the record goes (`Passing.py`, [results](passing-results.txt))

The port that light meets is the record. Interference runs from 0 (a full record) to 1 (none). The rules for one join and one node are proved in [`Passing.lean`](../../Distinctions/Passing.lean).

* **Along a loop, a mirror mark cancels at each join.** After the joins have closed: 0 at the first port of a join, 1 at its second. Before they close: 0 until the loop is complete, then 1.
* **Other marks:** with a crossed mirror or an opposite, each loop gives a sign that its ways fix, turn or no turn. Over all ways that averages to 0. A mark 5, 10 or 22.5 degrees from the mirror keeps 0.912, 0.689 or 0.125.
* **An extra record at each port** takes interference from 1 to 0. Meeting each of them a second time brings it back.

**Put in by hand:** that the light meets each port on its route once, with the same mark. For the mirror, see the next part.

## Why the mirror (`OnlyMirror.py`, [results](only-mirror-results.txt))

Marks are mirrors whose axis is turned by an angle `a`: 0 is the mirror, 45 degrees the crossed mirror. What one node and one join do is proved in [`OnlyMirror.lean`](../../Distinctions/OnlyMirror.lean).

* **Round `n` nodes, `cos^(2n) 2a` of the interference is left**, before the joins close, and after if the ways are not known. Run for three nodes. At 100 nodes half is gone at 2.4 degrees.
* **After the joins, with the ways known, the crossed mirror interferes fully too.** A loop gives it `−1` in half the cases, with no link turned, so about half the atoms would hardly decay.
* **If it meets all three ports of every node** it always gets `+1`, before and after.

**Put in by hand:** the pulls in the decay, and that the joined ports stay in the way in which they closed.

## Growing graphs and many routes (`Growing.py`, [results](growing-results.txt))

Proved in part in [`ManyRoutes.lean`](../../Distinctions/ManyRoutes.lean).

* **When the light comes makes no difference.** Six joins closed one at a time, in four orders, with light at every stage: the same result for every pattern of ways, for the mirror, the crossed mirror, the opposite and two tilted mirrors.
* **The crossed mirror's signs are independent** in that graph: over any set of joins but all six, as many are odd as even.
* **Many routes across a hexagon grid:** the crossed mirror has `1/N` of the strength of the mirror for `N` routes. With 0.06% of the links an eighth, the mirror keeps 0.965 over 20 steps and 0.811 over 100.

**Put in by hand:** that the light takes every forward route, with equal strength.

## Many atoms, and a measurement (`ManyAtoms.py`, [results](many-atoms-results.txt))

If the marks near an atom stay as they are, atoms of one kind have different rates, and the half-life of a sample gets longer with age. Compared with manganese-56 in four ranges of age up to 45 half-lives (Norman and others, 1988, [preprint](https://escholarship.org/uc/item/5568p03n), Table II).

* **The plain law fits.** A bell-shaped spread of the rates can be at most 1.6%.
* **Marks that stay, on 0.06% of links, one link on each route:** 3 to 46 equal routes are ruled out. With 10 links on each route it takes 215 routes to fit.
* **Marks that change** fit with few routes too, if they are drawn anew about once in a half-life.
* **Light:** half of the interference of two routes is gone after 1,155 links that only one of them takes.

**Put in by hand:** that a beta decay has routes like those of light, that routes are equal and share no links, and the 0.06% itself.

## What is known, and what is put in

This closely matches error correction with the toric code. **Put in by hand:** the turn, and the hexagon grid. ([`TurnSize.lean`](../../Distinctions/TurnSize.lean) has what does and does not limit the turn.) **Not here:** anything that moves.

`Figure.py` draws the figure for the note.
