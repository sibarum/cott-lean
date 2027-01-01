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
* **This is one pair, alone.** In space each pair is joined to its neighbours and has to turn with them. That takes away room, and room is the whole reason here. It may not survive.
* **It is not quite the known story.** There, empty is on top of a hill, and a typed number puts it there. Here empty is a small hollow beside a long valley. A test that tells them apart would be the thing to find.
* The sizes are in units that the graph makes for itself. They say nothing yet about the masses of the three families.

The proofs are in [HeldPair.lean](../../AlgebraicPhysics/HeldPair.lean).

## Run it

```
python search.py bare      # about 25 s, writes what is in bare.txt
python search.py halves    # about 35 s, halves.txt
python where.py            # about 45 s, where.txt
python open_mass.py        # under a second, mass.txt
python hold.py             # 5 s, hold.txt
python cool.py             # 40 s, cool.txt
```

All but `open_mass.py` use 12 processes. Set `SEED` to start from other numbers.
