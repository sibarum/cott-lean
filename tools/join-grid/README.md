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
* **Only the ends count, not the lines.** For something of the mirror kind two routes differ by `−1` exactly when an odd number of ends lies between them.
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
* **Ends come from links that differ, not from small turns.** A crossed mirror or an opposite is harmless only if every link has it. About 19% of the links move a line, and about 47% of the hexagons get an end, where half is the most. That
  is well past the tipping point.

So plain counting gives a grid about as disordered as it can be. **Not done:** links with loops in them, and the links that do not keep opposites, which are left out without a reason from the theory.

## What is known, and what is put in

This closely matches error correction with the toric code. **Put in by hand:** the turn, and the hexagon grid. ([`TurnSize.lean`](../../Distinctions/TurnSize.lean) has what does and does not limit the turn.) **Not here:** anything that moves.

`Figure.py` draws the figure for the note.
