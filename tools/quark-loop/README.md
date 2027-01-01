# A quark's two loops

Part of the [cott-lean documentation](../../README.md#documentation).

The [sketch of matter](https://sibarum.github.io/research/what-matter-might-look-like.html) gives a quark two loops of + and ×. One holds a third of a turn. The other holds its left and right halves. They were only drawn side by side. What is the smallest graph that has both?

## The rules

* A node is `a + b = c` or `a x b = c`. Ports with the same name are joined.
* No number is typed in: no 1, no 0, no −1. Solutions with a 0 in them do not count.
* A graph **forces** a turn when every solution found has it.

What was expected is in [expected.txt](expected.txt), written before the run.

## What came out

**Three nodes are enough for a third of a turn**, and they need no number:

```
a + b = c
a x b = k
c x c = k
```

Then b is a, turned by a third. The loop in the sketch needed −1 and 1 to be typed in. This one does not.

**With three nodes, a third is the only turn that can be forced** (a sixth, c/a, always comes with it). Every connected graph was tried:

| Nodes | Graphs | Force a third | Force any other turn |
|---|---|---|---|
| 1 | 1 | 0 | 0 |
| 2 | 26 | 0 | 0 |
| 3 | 815 | 17 | 0 |
| 4 | 39,223 | about 740 | about 410 a quarter, and a few a ninth or a twelfth |

This was not expected. The dull answer, that other turns are just as easy, was the one written down. Some three-node graphs allow fifths or sevenths, such as `a x a = b, b x b = c, c x c = a`, but they also allow a = b = c = 1, so they force nothing.

**One loop cannot be both.** The halves are a loop of the same shape: with A = E − p and B = E + p they give A + B = 2E and A × B = m × m. That loop holds a third of a turn exactly when E is half of m. But a quark that moves has E of at least m. So it takes a second loop.

**Three more nodes are needed, and three do it.** The graph of the halves has five nodes. The quark has to stay free to move, and to have any mass and size:

| Nodes added | Graphs | Force a third | Force a quarter |
|---|---|---|---|
| 1 | 24 | 0 | 0 |
| 2 | 1,868 | 0 | 0 |
| 3 | 188,240 | 85 | 18 |

So a graph with both exists. It has eight nodes, for example the halves and `u + n = o, u x n = p, o x o = p`.

**Turn one half and the other turns alike.** If u is turned, v must turn by the same amount, with no node added for it. Nature does that with the turns of the strong force. (It does not do it with the weak force, which treats left and right differently.)

## What did not come out

* **The two loops do not need each other.** The third can be attached to the mass or the energy as well as to a half ([where.txt](where.txt)), and the quark works without it. They fit together and nothing makes them.
* **No charge.** The halves can be multiplied by any factor and still fit. So one quark alone picks no charge, and does not ask for thirds. A charge can only come from how quarks join.
* **Not why nature has three.** What came out is that a third is the cheapest turn for a loop to force. That this is the reason for three ports on a quark is a guess.

## What is proved, and what is searched

[OneLoop.lean](../../AlgebraicPhysics/OneLoop.lean) proves that the three nodes force a third, that the loop of the halves holds one only when E is half of m, that real energies rule this out, and that both halves turn alike by any factor.

The tables are searches with numbers, not proofs. Each graph is solved from random starts, 24 times, and 400 times where anything turned up or the graphs were few. The small cases gave the same counts from several seeds. At four nodes, and at three added, a seed changes a few counts by about 1%, because a rare solution can be missed. The first version used 24 starts throughout and called a graph forced that was not.

The mathematics is ordinary: a² + ab + b² = 0 is a third of a turn, and the halves are Dirac's equation in one direction.

# Opening the mass

Turning one half turns the other, but the weak force turns only the left half. So the quark above is wrong as it stands. The proof has one way out: it takes the mass to be a plain number. What if it is an open port? [expected-mass.txt](expected-mass.txt) was written before the run, and came out as expected. The run is in [mass.txt](mass.txt).

```
A · u = x · v        u left, v right
B · v = y · u        x and y: the two places of the mass
```

**One port is not enough.** The mass stands in two places. When u turns, the first has to turn with it and the second against it. If both are one port, the left half can make half a turn and nothing else. With two ports that turn oppositely any turn is allowed, and the mass x × y stays as it was.

**One pair does for all kinds.** With nature's numbers typed in, every way for the kinds to share ports was tried. Up, down, neutrino and electron can all use one pair. Up and neutrino take it crossed, with x and y swapped. The pair was added to let the weak force turn a quark, and the electron fits it without anything more. (For the neutrino this assumes a right half, which nobody has seen.)

**Up and down then differ by as much as neutrino and electron do.** That is one charge of the electron, if the neutrino has none. If up and down took the pair the same way round, they would have the same charge.

**Thirds follow if three quarks make a whole.** With a gap of 1, and a whole number for two ups and a down, there are three cases, up to whole numbers:

| Up | Down | |
|---|---|---|
| 2/3 | −1/3 | nature's quarks |
| 1/3 | −2/3 | the same pair seen from the other side: an antidown and an antiup |
| 1 | 0 | whole already, so nothing keeps such a quark from standing alone |

So a quark that cannot stand alone has thirds, and the smallest ones are nature's.

## What is put in, and what is missing

* Put in: that the weak force turns only the left half; nature's numbers, for the sharing; that the neutrino has no charge; that three quarks make a whole.
* **Nothing here holds the pair at a value**; the next part looks for that. A free pair is no mass at all. In known physics this pair is the Higgs field, and why it has a value is put in there too.
* Each kind still needs its own number, times the pair, for its own mass. So three families are as unexplained as before.
* This is known physics in our words. Only the turns were followed here, not the forces.

The steps are proved in [OpenMass.lean](../../AlgebraicPhysics/OpenMass.lean).

# What holds the pair

A pair at zero gives no mass. What small graph holds x × y at a size, lets the pair turn freely, and has no number typed in? [expected-hold.txt](expected-hold.txt) was written before the run. One of its three expectations failed.

**Two nodes are enough:**

```
x · y = p        the size of the pair
p · x = x        turning x by that size changes nothing
```

Either x is 0, or the size is exactly 1. The pair can still be turned by any amount. All graphs of up to three nodes were tried ([hold.txt](hold.txt)):

| Nodes | Sizes that a mass could have |
|---|---|
| 1 | none |
| 2 | 1 |
| 3 | 1/4, 1/2, 1, 2, 4 |

**Empty is always allowed.** If every port is 0, every + and every × is satisfied. So no graph without a typed number can rule out an empty pair, and empty has no mismatch at all (proved).

**But the pair is rarely empty.** Let it jiggle, with the weight exp(−mismatch/T), and cool it. The share of the time that it is held:

| T | `x y = p, p x = x` | `x y = p, p p = p` |
|---|---|---|
| 0.03 | 0.84 | 0.62 |
| 0.01 | 0.92 | 0.64 |
| 0.001 | 0.975 | 0.66 |
| 0.0001 | 0.992 | 0.66 |

The first graph heads for always held. That was not expected. The reason is room. Empty is one point. Held is a whole circle, one place for every turn. The colder it gets, the more that counts: the odds are about 1.25/√T to 1. In the second graph nothing holds x near zero directly, so empty has as much room, and it stays at two to one.

The same came out of a separate simulation with random steps, from an empty and from a held start ([cool.txt](cool.txt)). With small steps only, some copies get stuck: 46% end held when cooled fast, and 86% when cooled 100 times slower.

## What it does not show

* **The weight is a rule we chose.** It is the one used for the links, but the result rests on it. Without jiggling, held and empty are equals.
* **This is one pair, alone.** In space each pair is joined to its neighbours and has to turn with them. That takes away room, and room is the whole reason here. **It did not survive**: see the next part.
* **It is not quite the known story.** There, empty is on top of a hill, and a typed number puts it there. Here empty is a small hollow beside a long valley. A test that tells them apart would be the thing to find.
* The sizes are in units that the graph makes for itself. They say nothing yet about the masses of the three families.

The proofs are in [HeldPair.lean](../../AlgebraicPhysics/HeldPair.lean).

# Many pairs, joined

Put a pair at every place of a grid and join each to its neighbours with one more node: a neighbour's x, turned along the link, should give this x. Its mismatch counts as much as any other, k = 1. [expected-grid.txt](expected-grid.txt) was written in steps, each before its run.

**Empty wins.** For `x y = p, p x = x`, half of the grid started held and half empty. Empty took over everywhere, in 3D and 4D, whether the links' turns were all set alike or free ([grid.txt](grid.txt)). Alone, a pair gains a whole circle of room. On a grid all turns follow each other, and the circle is there once for the whole grid, not once for each place. Joined less than about a fiftieth as strongly (k = 0.02), held wins again, but then 0.02 is a number typed in.

**Every other small graph was tried** ([joined.txt](joined.txt), [joined-all.txt](joined-all.txt)). When cold, the room of a state can be counted from its stiffness. Of the 152 graphs of two or three nodes that can hold a size:

| Joined to the neighbours, k = 1, 3D | Held wins | Empty wins | No fixed size wins |
|---|---|---|---|
| only x | 27 | 116 | 9 |
| every port | 1 | 142 | 9 |

Of the 27, all but one win by a spare port that is free to be anything, which is room without limit and not to be trusted.

**One is left**: `p + p = q, x y = q, p q = p`. Simulated from half and half, it became held everywhere ([grid-any.txt](grid-any.txt)). But only if p and q are not joined to their neighbours, and only if the links' turns are all set alike. With p and q joined, or with links free to turn, empty took over ([grid-free.txt](grid-free.txt)). One could say that only x has to be compared along a link because only x can turn. That reason came after the result.

**Two were undecided** ([grid-starts.txt](grid-starts.txt)): `x y = p, p q = q`, which drifts to a size near 0.3, and `x y = p, p q = q, q r = r`, the one that wins with every port joined. They ended where their start left them, so nothing is shown.

## What this means

* The guess that a pair is held because held has more room is sunk, as a general reason.
* The smaller results stand: two nodes fix the size at 1 with no number typed in, and no such graph rules out empty.
* All of this is in ordinary numbers, where a × b = b × a. In larger number systems `p × p = p` has more solutions, one for every direction. A distinction can also rule out empty without a number typed in: p × p = p, and not p + p = p ([alignment](../../AlgebraicPhysics/docs/alignment.md)).
* What is missing has to make empty costly, or hold the links' turns alike, and not only give held more room.
* The links were at two extremes: all turns set alike, or all free. Links with a weight of their own, as in the work on forces, lie between. That was not run.

# One pair for the halves and the mass

So far the two halves were typed in, and the mass joined them. In a system where the order of a product matters ([alignment](../../AlgebraicPhysics/docs/alignment.md)) one pair of ports gives both. [expected-rebuild.txt](expected-rebuild.txt) was written before the run.

```
a x a = 0      b x b = 0      a x b + b x a = 1
```

* **The halves are a × b and b × a.** Each is kept by ×, they add to 1, and they multiply to 0. Left and right are the same two ports, taken in the two orders.
* **The ports themselves are the mass.** a carries the right half to the left, and b carries the left to the right. With sizes x and y the mass is x a + y b.
* **Einstein's relation follows**: the energy squared is P² + x y. So x × y is the mass squared.
* **The two places of the mass turn oppositely.** Above, that had to be asked for. Here turning the left half does it.

## More directions of motion

This quark moves in one direction. Every direction of motion has to be at right angles to the others, and to the mass. The mass needs two such places, so that it has a circle to turn in. [rebuild.py](rebuild.py) tries every choice for one, two and three pairs ([rebuild.txt](rebuild.txt)):

| Pairs of ports | Parts of the quark | Directions at right angles | Less two for the mass: directions of motion |
|---|---|---|---|
| 1 | 2 | 3 | 1 |
| 2 | 4 | 5 | **3** |
| 3 | 8 | 7 | 5 |

**Two pairs give a quark with four parts, which is what a real one has**: left and right, each with two spins. Three directions of motion and a mass that can turn fill it exactly.

**A fourth direction of motion takes one of the two places of the mass.** There is room for four directions if the mass has only one place, but then nothing tells left from right, and the weak force could not act on the left alone. To have four directions and both halves takes three pairs, which is twice as many parts as a quark has.

Our theory takes space to have four directions, of which three show. So either the quark does not move in the fourth, or motion in the fourth is one of the two places of its mass. In the sums the two look the same: both add a square to the energy squared. That is a guess (A13 in the [list](../../docs/guesses.md)).

## What is put in

* The 1 and the 0 in the rules of the pair. All zeros breaks them, so empty is ruled out for the pair itself. The sizes x and y are still free, and can be 0.
* That the quark has two pairs. Three directions follow from that, and from a mass that can turn, and not from nothing.
* The third of a turn and the charges are not in this part.

It is known physics: Dirac's equation, and the count is a known one. The one-direction case is proved in [OnePair.lean](../../AlgebraicPhysics/OnePair.lean). The count tries all products of the ports exactly.

# One family from five pairs

The third of a turn still stood apart. Give the quark one more pair for each of its three ports, and two for the weak force. Each pair is filled or empty, and ports of different pairs change sign when swapped. That makes 32 states. [family.py](family.py) builds them all with whole numbers ([family.txt](family.txt)). [expected-family.txt](expected-family.txt) was written before the run, and all of it came out.

| Filled among pairs 1, 2, 3 | Ways | Thirds left over | Pair 4 empty | Pair 4 filled |
|---|---|---|---|---|
| 0 | 1 | none | neutrino, 0 | electron, −1 |
| 2 | 3 | two | up, 2/3 | down, −1/3 |
| 1 | 3 | one | antidown, 1/3 | antiup, −2/3 |
| 3 | 1 | none | antielectron, 1 | antineutrino, 0 |

Pair 5, filled or empty, gives each of them its two halves. That is every state, and every particle of one family, with nothing over.

* **The third of a turn and the charge are one count.** Turn the three pairs by a third each, and a state turns by as many thirds as it has pairs filled. The charge is the same number of thirds, up to whole charges. The sketch had to say that "the charge fits the turn".
* **The electron belongs.** It is the state with none of the three filled, so it has no thirds, and stands alone.
* **The mass pair is pair 5.** It is the only one that keeps the charge. It joins the two halves of each particle, as in the rebuilt quark.
* **The weak force acts on one half only.** A weak turn moves a filling between pairs 4 and 5, so it needs exactly one of them filled. Of the two halves of any particle that holds for one. Nobody asked for it.
* **The joint J comes out.** Multiply the three ports, and turn them by any amounts: the product is multiplied by J of the turn, minus signs and all.
* **One input fixes the charges.** If the neutrino is neutral and the electron has −1, the quarks have 2/3 and −1/3. Of 226 ways to give the ports charges in thirds, only this one gives nature's, apart from reading a port as filled or empty.

## What could sink it

* **Quarks that turn into electrons.** The same kind of turn that mixes pairs 4 and 5 could mix 1 with 4, and take an electron to an antidown. Then protons would decay, and nobody has seen one do so. Twelve such turns are there, and nothing in the pairs forbids them. Something has to: see the next part.
* **One family, not three.** Nothing here repeats.
* **Three and two are put in.** Three ports for a quark and two for the weak force make the five pairs.
* **A right half of the neutrino** is needed, and has not been seen.
* The masses are still free numbers.

The pattern is a known one, called the sixteen of SO(10), and was found in the 1970s. What is ours is only the way to it: pairs of ports that are kept by × in either order. The key steps are proved in [FivePairs.lean](../../AlgebraicPhysics/FivePairs.lean).

# What keeps a quark a quark

Five pairs hold ten directions, and so 45 turns. Nature uses 12 for its forces: 8 strong, 3 weak and 1 more. Once the mass is there 9 are left, 8 strong and 1 electric. What picks them out? [expected-keep.txt](expected-keep.txt) was written before the run, and all of it came out ([keep.txt](keep.txt)).

**The unwanted turns take matter to antimatter**: an electron to an antidown. Matter or antimatter is whether an even or an odd number is filled among the quark's three pairs. So ask that turns keep that distinction. Ask also that the state with nothing filled stays as it is:

| What is kept | Turns left | In separate groups |
|---|---|---|
| nothing asked | 45 | |
| matter stays matter | 21 | 15, 3, 3 |
| nothing stays nothing | 24 | 24 |
| **both** | **12** | **8, 3, 1** |
| both, and the mass pair | 9 | 8, 1 |

The last two are nature's forces, before and after the mass. Then no quark turns into anything but a quark, and the number of quarks never changes by such a turn.

**The distinction does a second job.** The weak force moves one half of matter, and the *other* half of antimatter. That is so in nature, and here it follows: which half it moves is matter or antimatter, compared with the side.

**Where three and two come from.** The ten directions can be split by a distinction in 511 ways. Ten of them leave 12 turns, and all ten are a split of whole pairs into two and three. Splits of one and four leave 16. Of the ways to part five whole pairs in two groups, three and two is the only one where both groups have something to turn into. So three and two need not be put in apart, once there are five pairs and one such distinction.

## Why these two?

**Not because of how links join.** The hope was that a link whose turn breaks a rule could not close a loop. It can: turns that undo each other close a loop, whatever they are. Two unwanted turns on a loop can even leave a wanted one behind. Joining asks only for all or nothing: whatever some turns make together has to be allowed too. Nine sets of turns that hold nature's 12 pass that, from 12 to all 45 ([join.txt](join.txt), with [expected-join.txt](expected-join.txt) written before).

**But one rule can take the place of the first**: *the right half of the electron stays itself*. It may be turned as a whole, and no turn makes anything else of it. Like the right half of the neutrino, the state with nothing filled, it has no thirds and is not moved by the weak force.

| What is asked | Turns left | In separate groups |
|---|---|---|
| right neutrino and right electron stay themselves | 13 | 8, 3, 1, 1 |
| **and the neutrino is neutral, so not turned at all** | **12** | **8, 3, 1** |
| no half of either is turned at all | 8 | 8, the strong force |

Matter then stays apart from antimatter without being asked, and the three pairs stay apart from the two. A neutral neutrino was put in already, for the charges. So what is left to explain is only why these two can stand alone. That is nearer to something seen: electrons do.

It need not be those two. Of the 240 ways to pick two states on the same side, one not turned and one itself, 160 leave 12 turns and the others 16. They are the ones where the two states differ in two pairs. So the split into three and two is no more than that: two states that stand alone, and differ in two of five pairs.

**How much this explains.** It is a shorter way to say the same thing, and not yet a reason. If one turn mixed an electron with quarks, and its pull never faded, a lone electron could not exist. But such a pull could also be broken, as the weak one is, and then the electron would be free all the same.

## What is not shown

* **Why these two are kept.** They were chosen because they work, and the second job of the first is the only check on that. "Nothing stays nothing" is natural here, and it means that the right half of the neutrino feels no force. That fits its never having been seen.
* **Nature may only make the other turns rare**, and not forbid them. A proton seen to decay into an antielectron would sink the rule.
* This is about turns carried by links. In known physics there is one more, very rare, way for the count of quarks to change, and this does not treat it.
* Why five pairs, and why three families.

It is known mathematics: nature's turns are what two larger patterns, SU(5) and the one of Pati and Salam, have in common. The moves are proved in [KeptApart.lean](../../AlgebraicPhysics/KeptApart.lean), and the counts of turns are computed.

# Why three families?

Nature has one family three times. Charges and turns are the same, and only the masses differ. So whatever makes the copies is not seen by any of the 12 turns. [expected-three.txt](expected-three.txt) was written before the run, and says what would count: a rule made for something else that gives three, and neither two nor four. **None was found.** Four ways were tried ([three.txt](three.txt)):

**1. More pairs of the same kind: fails.** They give 1, 2, 4, 8 copies, never three. Worse, each copy brings a mirrored one, in which the weak force takes the other half. Nature has none of those.

**2. A value with a few solutions: room, and no reason.** Small graphs of + and × have one, two, three, four and more solutions. Two is the most common, and nothing singles out three.

**3. The largest number system: a real limit of three, with half of what is needed.** Take several p with p × p = p that share a whole, so that they add to 1 and no two overlap. In ordinary numbers, complex numbers and quaternions there can be any number of them. In the octonions, the largest of these systems, more than three is not consistent. Nobody puts that three in. And it fits better than expected: an octonion has eight parts, which the strong force sees as 1, 1, 3 and 3, just like the eight states of a quark's three pairs. A grid of three has three octonions, so three copies. But it has no room for the two weak pairs: 24 places, where three families need 96 states. This is a known idea, and it is unfinished in known physics too. The next part follows it, and it fails.

**4. The masses: a striking number, and no reason.** Take the roots of the masses of electron, muon and tau as a direction. Its alignment with (1, 1, 1), all equal, is

| | Alignment |
|---|---|
| electron, muon, tau | **0.500002** |
| up, charm, top | 0.393 |
| down, strange, bottom | 0.456 |

One half is what the [polarizer rule](../../AlgebraicPhysics/docs/alignment.md) gives for two directions at right angles. It is the same as saying that the three roots are three places a third of a turn apart on a circle of a fixed size. Koide found this in 1981, and nobody knows why it holds. Masses drawn at random come this close about once in 150,000 draws. But people have tried many formulas on these masses, and it fails for the quarks, so it may be luck.

It can be tested. An alignment of exactly one half needs a tau of 1776.969 MeV. The [measured value](https://pdglive.lbl.gov/view/S035M) is 1776.93, give or take 0.09. The masses of the quarks are not all given at one scale, so their two rows are rough.

## The octonions, followed

A grid of three octonions stops at three by itself. Can the weak pairs be added, and does each copy then get the charges of a family? [expected-octo.txt](expected-octo.txt) was written before the run ([octo.txt](octo.txt)).

**Multiplying the octonions by a second system breaks the rule.** Octonions times quaternions have 8 × 4 = 32 places, which is one family. But p × p = p is then no longer consistent, for three or even for one. Octonions times complex numbers fail from two on.

**Putting the weak states beside the grid keeps the limit**, as a label that p × p = p does not see. There are then 3 × 32 = 96 states, as many as three families need. But the charge is lost:

| Turns that keep the grid's rules | How many |
|---|---|
| all | 52 |
| that leave each copy to itself | 28 |
| and do the same in all three | 14 |
| of these, the strong force | 8 |
| **that could be a charge, the same in all three** | **0** |

There are two turns that could be a charge. In each of them the three copies turn by amounts that **add up to zero**, so they can never be equal. Nature’s families have the same charges. Keeping only the joint J of the grid, and not all its rules, gives the same zero.

So within the grid, the limit of three and equal charges cannot both be had. The guess that this is why there are three families is dropped in this form. A way out would have to take the charge from somewhere other than turns of the grid. The next section tries one.

## Octonions with dual numbers

A dual number has a part e with e e = 0. [expected-dual.txt](expected-dual.txt) was written before the run ([dual.txt](dual.txt)).

- **The limit of three survives**, if the added units commute and the mirror leaves them alone. If the mirror flips e, or if the order of the added units matters, p × p = p is already inconsistent for two. A whole pair of ports (a a = 0, b b = 0, a b + b a = 1) fails that way too.
- **An equal charge becomes possible.** It acts on the added units and not on the grid, so it is the same in all three copies. A single e can only be stretched. Two of them, x and y, can be turned into each other if x x = y y.
- **That charge cannot see the octonion.** Quark places and electron places get exactly the same charge, in all four systems tried. So there are no thirds.
- **The e part is not a new state.** In p × p = p it is a direction in which p can change, 16 numbers for each p. Nothing made of e alone has p × p = p, except 0.

So dual numbers give the equal charge that the octonions lacked, but not the thirds. Anything that commutes and is put beside the grid in this way should do the same, because the strong force leaves no charge inside the grid that is equal in all three copies. That general statement was not proved here.

## Run it

```
python search.py bare      # about 25 s, writes what is in bare.txt
python search.py halves    # about 35 s, halves.txt
python where.py            # about 45 s, where.txt
python open_mass.py        # under a second, mass.txt
python hold.py             # 5 s, hold.txt
python cool.py             # 40 s, cool.txt
python rebuild.py          # 5 s, rebuild.txt
python family.py           # 1 s, family.txt
python keep.py             # 1 s, keep.txt
python join.py             # 10 s, join.txt
python three.py            # 10 s, three.txt
python octo.py             # 1 s, octo.txt
python dual.py             # 2 s, dual.txt
python grid.py 700         # 25 s, grid.txt
python joined.py           # 30 s, joined.txt; with "all", joined-all.txt
python grid_any.py 4000    # 20 s, grid-any.txt
python grid_any.py 3000 free      # grid-free.txt
python grid_any.py 25000 starts   # 160 s, grid-starts.txt
```

All but `open_mass.py`, `rebuild.py`, `family.py`, `keep.py`, `join.py`, `octo.py` and `dual.py` use 9 to 14 processes. Set `SEED` to start from other numbers.
