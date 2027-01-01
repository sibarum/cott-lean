# What we guess

Part of the [cott-lean documentation](../README.md#documentation).

The [assumptions list](assumptions.md) holds what our results take for granted. This page holds what we would like to be true and have not shown. Each guess says what speaks for it, what would sink it, and what to try next.

* **Leaning for**: something we did not put in points that way.
* **Open**: no evidence either way, or only that it fits.
* **In trouble**: a test went against it, or it clashes with another guess.
* **Dropped**: failed, and kept here so that we know why.

Agreement with known physics that we typed in is not evidence. Where a guess is ordinary physics in our words, the row says **known**.

Where each force and each particle stands is on the [roadmap](https://sibarum.github.io/research/roadmap.html).

## The guesses

### Matter

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| A1 | Matter is what no renaming removes, and the first such thing is a loop | Open | Turns on a tree can all be renamed away, and turns round a loop cannot | A thing that is there and has no loop in it. The electron is the one to try | Say what loop an electron is, or say that it has none |
| A2 | A quark's third of a turn and its two halves come from one graph | Fits, and **known**. Both come from pairs of ports of one kind, see A14. An earlier graph of eight nodes held both, and nothing made them belong together ([quark-loop](../tools/quark-loop/README.md)) | The third, the halves and the charge are counts of filled pairs | See A14 | See A14 |
| A3 | The proton is three quarks at one joint | Leaning for, more than before, and **known**. Three held quarks have 25 to 40% more field in the middle than three separate pulls would give, wherever the lines are started ([pair-force](../tools/pair-force/README.md)) | The energies go the same way from about 0.6 fm | It could have been sunk by nothing left over in the middle. Still could: the extra shrinking away at larger sizes | The joint is broad and covers the triangle. Say what that means for the sketch, where it is a point |
| A4 | The -1 round the three lines does something in a real proton | Open | It is there for any lengths and directions ([Star.lean](../AlgebraicPhysics/Star.lean)) | Energies that are the same with and without it | Say what it would change. Until then it cannot be tested |
| A5 | One kind of joint keeps quarks apart in a proton and keeps electrons apart in a chair | In trouble | Both change sign when two are swapped | The joint is about the three ports of quarks, and electrons have no such ports | Find a sign for two electrons that does not use the joint of quarks |
| A6 | The count of quarks is kept because names are not facts | Open | The quantum side already takes any turn of a pair as only a name (Q5) | A quark's number that cannot be held as such a pair. See also clash 1 | Try to write a quark's number as the turn of a pair at a port |
| A7 | Thirds of a charge come from a pattern that repeats every three | Open | Walls on a ring get thirds from whole electrons ([crystal](../tools/crystal/README.md)) | The 3 was chosen, and a count of quarks is missing there | Only with a reason for the 3. See A8 |
| A8 | There are three kinds of port because a third is the cheapest turn that a loop can force | Open, and new | Of all 815 graphs of three nodes, 17 force a turn, and it is always a third. Smaller graphs force none. This was not expected ([quark-loop](../tools/quark-loop/README.md)) | The result hanging on the rules of the search, which has only + and × with three ports and no 0 | Say how a third of a turn leads to three ports. Try the search with other rules |
| A9 | The mass of a quark is not a number but two open ports that turn oppositely, and every kind of matter is joined to the same pair | Fits, and **known**: it is the Higgs field in our words ([quark-loop](../tools/quark-loop/README.md)) | The weak force turns only the left half, and a plain number does not allow that. The pair was added for quarks, and the electron fits it too | A kind whose mass does not fit the pair. A neutrino without a right half would leave its mass unexplained | See A10 |
| A10 | The mass pair is held because held has more room than empty: a circle of turns against one point | Dropped as a general reason. True for one pair alone, where two nodes hold the size with no number typed in. Joined on a grid, empty takes over ([quark-loop](../tools/quark-loop/README.md)) | One small graph of 152 stays held when joined, if only x is joined and the links' turns are alike | It was sunk by neighbours having to turn together, which takes the circle away | Find what makes empty costly, see A11. Links with a weight of their own were not run |
| A11 | The mass pair is held by a distinction: its size is kept by × and not by + | Open, and new | It allows 1 and rules out empty, with no number typed in ([alignment](../AlgebraicPhysics/docs/alignment.md)) | No ripple in the size on a grid. Nature has one, the Higgs particle | Fix the size at every place, and look for a ripple over larger distances |
| A12 | Left and right halves are the two solutions of p × p = p for one direction and its opposite | Fits, and **known** (Dirac). One pair of ports gives both halves, the mass between them, and why its two places turn oppositely ([quark-loop](../tools/quark-loop/README.md)) | It replaces three things that were typed in. Two pairs give the four parts of a real quark, and three directions of motion | It could have been sunk by a quark with three directions needing more than four parts | Done, see A14 |
| A13 | Motion in the hidden fourth direction is one of the two places of the mass | Open, and new | A quark of four parts has no room for a fourth direction beside three and a mass that can turn. Both add a square to the energy squared | A mass that turns freely when one of its two places is a direction of space. The other place would have to turn into that direction | Say what turning the left half does to the hidden direction, and compare with F1 |
| A14 | One family of matter is five pairs of ports, each filled or empty: three for a quark's ports and two for the weak force | Fits, and **known** (the sixteen of SO(10)) | 32 states, and each is a half of a known particle, the electron too. The weak force on one half only, the joint J and the charges come out ([quark-loop](../tools/quark-loop/README.md)) | Protons that never decay, if nothing forbids the turns that mix the three pairs with the two. Or no right half of the neutrino | A15 for what keeps the three apart from the two. Also, why there are three families |
| A15 | Turns on links keep two things: matter apart from antimatter, and nothing as nothing | Open. It leaves exactly nature's 12 turns, 8 strong, 3 weak and 1, and the mass leaves 9 ([quark-loop](../tools/quark-loop/README.md)). As mathematics it is **known** | The first also says why the weak force takes the other half of antimatter, and keeps the number of quarks (A6) | A proton that decays into an antielectron. Or a force on the right half of the neutrino | How links join does not give a reason: unwanted turns close loops too. One rule can replace the first: the right half of the electron stays itself. Say why it and the right neutrino can stand alone |
| A16 | There are three families because no more than three p with p × p = p can share a whole in the octonions | Dropped in this form. The limit of three holds, and there is room for 96 states with the weak ones beside the grid, but turns of the grid cannot give the copies the same charge. Dual numbers beside it can, but then quarks and electrons are charged alike ([quark-loop](../tools/quark-loop/README.md)) | Three is a limit that nobody puts in, and the strong force is the same in all three | It was sunk by the charge: any turn of the grid that could be one adds up to zero over the three copies | Only with a charge that is the same in all three copies and still tells a quark from an electron |
| A17 | The roots of the masses of electron, muon and tau have alignment one half with (1, 1, 1) | Open. **Known** (Koide, 1981), and unexplained | It holds to about 5 parts in a million, which is as well as it is measured | A tau that is not 1776.969 MeV. Now measured: 1776.93, give or take 0.09. It already fails for quarks | Look for a rule that gives the one half. Without one it may be luck |

### Do constraints have a physical presence?

This is two guesses, and they did not do equally well.

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| B1 | A constraint is a small object with a place and a shape: a point for the joint, strings for the lines | Dropped | | Tried. A proton 2.4 times too heavy and half as wide ([ProtonSize.py](../tools/pair-force/ProtonSize.py)). The calculation was a quick one, with a round cloud for the quarks, so it sinks this version and not every version | |
| B2 | The links hold energy, and that energy is spread out and has a size | Shown on the grid, and **known**. Between two held quarks the field keeps a line about 0.7 fm across, which holds as much per step at 6 steps as at 4. Between electric charges it thins out ([pair-force](../tools/pair-force/README.md)) | On the grid most of the proton's mass belongs to no quark. The same kind of quarks with spread out links give a mass much nearer to the real one | It could have been sunk by energy that does not gather between the charges | A longer line, to see that it stays narrow |

So the idea was not a dead end, but the picture was wrong. What has presence is not the constraint as an object. It is the energy held by the links around it.

### Electromagnetism

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| E1 | The electric and the strong force follow one rule. They differ only in what a turn acts on: a single number, or a triple | Leaning for, and **known**. It was run and passed: with single numbers the pull fades when `b` is above about 1.01 ([pair-force](../tools/pair-force/README.md)) | The same rule gives both pulls. But below 1.01 the pull lasts for single numbers too, so `b` has to be on the right side | It could have been sunk by a pull that never fades, for every `b` | Say why `b` is above 1.01 for single numbers |
| E3 | The light of the quantum note is this ripple | Leaning for, and **known** physics so far. At filters made of links it does the same on average. Its energy comes in equal steps that nobody put in, and one such piece does not set off two detectors ([pair-force](../tools/pair-force/README.md)) | The ripple has exactly two directions, both across its path, as polarization needs | The marks that light leaves in the quantum note, and how they cancel at a join, not being there for the ripple | Send the ripple past a join of a + and a ×, and see if it leaves the mirror mark that G8 assumes |
| E2 | Proton and electron match exactly because nothing else is consistent | Leaning for. **Known** in physics | Each electron carries -3 times the label of a quark, which follows from the list of particles and a known rule of consistency, with no charge put in ([Anomaly.lean](../AlgebraicPhysics/Anomaly.lean)). With one more bit, up or down, taken from nature, hydrogen adds to zero (`hydrogen_neutral`, [Occupancy.lean](../AlgebraicPhysics/Occupancy.lean)) | A reason of our own that gives another number | Say what that consistency is in terms of + and ×. |

### Gravity

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| F1 | Gravity is a straight path with one direction out of view | Open | The path and the pull come out with no pull put in, but the map that does it is **known** and fits by design | Light bent by the wrong amount. Newton gives half of what is measured | Work out how far light bends. Compared with Newton's answer, no number of ours goes in, so it is a real test |
| F2 | Space is what many atoms' own grids agree on | Open | A lump of atoms with their own orientations gives an even field, which a single one does not | Atoms need a shared direction to add up | Apply the rule for switching between probes to two such grids |
| F3 | What looks like expansion is matter growing heavier | In trouble | Atoms would shrink, and distances would seem to grow | Gravity that changes at anything near that rate, which tracking of the Moon rules out | Only if the count forces the pull to weaken at the matching rate |

### Weak force and decay

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| W1 | A hidden -1 between two routes changes how fast something decays | In trouble | It follows when the turned link is on a route ([join-grid](../tools/join-grid/README.md)) | If the defects stay put, a half-life would grow with age. Manganese-56 rules that out for 3 to 46 equal routes (G9 in the [assumptions list](assumptions.md)) | Only with many routes, or with defects that change |
| W2 | A down turns into an up by a change of its turn | Fits, with everything typed in from nature. The charge turns differ by -1, the electron carries it off, and the third left over does not take part ([neutron](../tools/neutron/README.md)) | The counts ask for one more piece, and it comes out as an antineutrino | It fits by its numbers and has no rule that does it | Say what joins the four: a link that turns a down into an up. Without it this is bookkeeping |

The guesses of the quantum note are on its own page, with what they rest on. The ones that matter most are G1, G2 and G8 in the [assumptions list](assumptions.md).

## Where our guesses clash

Two parts of the theory that cannot both be right are worth more than a guess alone.

1. **What is counted.** A6 keeps the number of quarks by itself. The older work on charges has only one count that treats both halves alike, in which an electron stands for -3 quarks. With that alone a proton could turn into an antielectron, and nobody has ever seen one do so. **Eased:** a neutron's decay fits both. If only ninths of a turn of all quarks are names, quarks can vanish only nine at a time. That is enough for all that has been seen, and the known theory keeps it too ([neutron](../tools/neutron/README.md)). A6 then asks for less. Why ninths is open. **Eased again:** if A15 holds, turns on links keep the number of quarks by themselves, so a proton cannot become an antielectron that way.
2. **Whether links carry it.** In the older work, links carry a turn for that same label. If every turn is free at every place, that should give one more force between lumps of matter, and none is seen. **Perhaps eased, by the same step:** turns in whole ninths, or in the twelfths of the older links, have a smallest step, and give no such force if `b` is large enough. In a middle range of `b` they would. Not run.
3. **Two sources of 1/distance².** Gravity gets it from a hidden direction, and E1 gets it from turns on links. Steps along the hidden direction also give forces like those of a magnet on a charge. Either the two are related, or one of them is an accident of the setting.

4. **Whether empty space has loops.** The sketch says it is a tree, where every turn can be renamed away. But light is a ripple in turns, and it crosses empty space. So empty space would have to have loops that leave nothing over, and light would be a small leftover passed along. The sketch page still draws the tree, and says that it is too simple.

What to do first is on the [roadmap](https://sibarum.github.io/research/roadmap.html#next).

## How to use it

* A guess that cannot say what would sink it is not ready. A4 is the one in the list now.
* When a test is run, write down beforehand what each answer would mean.
* When a guess becomes a result, move it to the results page and take it off this one. What it needed goes on the assumptions list.
* When it fails, keep the row and say how.
