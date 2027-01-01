# What we guess

Part of the [cott-lean documentation](../README.md#documentation).

The [assumptions list](assumptions.md) holds what our results take for granted. This page holds what we would like to be true and have not shown. Each guess says what speaks for it, what would sink it, and what to try next.

* **Leaning for**: something we did not put in points that way.
* **Open**: no evidence either way, or only that it fits.
* **In trouble**: a test went against it, or it clashes with another guess.
* **Dropped**: failed, and kept here so that we know why.

Agreement with known physics that we typed in is not evidence. Where a guess is ordinary physics in our words, the row says **known**.

## Where each force stands

| | What we have | What is missing |
|---|---|---|
| **Strong** | A pull that does not fade, four masses within 2% of published ones, ends that stand alone in threes. All of it **known** physics, done again in our setting | Why three. Links that feel the ends |
| **Gravity** | The pull 1/distance² and a comet's path from adding one pair again and again. The mathematics is **known** | Why steps take their total in ticks (M8). Any number that nature could contradict |
| **Electromagnetism** | More than it looks, but in older work that the sketch never used: turns on links that act on single numbers, and the electron that feels a field it never meets ([Gauge.lean](../AlgebraicPhysics/Gauge.lean), [AharonovBohm.lean](../CliffordMachine/AharonovBohm.lean)), and the charges ([charges.md](../AlgebraicPhysics/docs/charges.md)) | Electrons that the links feel. Why the force is as weak as it is. The run with single numbers gives the pull and the light, all of it **known** ([pair-force](../tools/pair-force/README.md)) |
| **Weak** | A decay with two routes ([Decay.lean](../Distinctions/Decay.lean)). That is how any decay goes, and not the weak force | Anything that turns a down into an up. Why only left halves take part |

## Where each particle stands

| | What we have | What is missing |
|---|---|---|
| **Quark** | Two halves coupled by a mass, a third of a turn left over, three ports | Nothing joins these three to each other. The masses and charges are put in |
| **Proton** | A joint that closes, and a mass that stays when the quarks weigh nothing | The count of quarks is assumed (M12) |
| **Neutron** | The same joint: up, down, down closes as well as up, up, down. In our mass runs all three ends weigh the same, so **the proton we measured is just as much a neutron** | What makes it different: a down quark that is heavier than an up, and the electric part. If the two weigh the same it cannot decay ([neutron](../tools/neutron/README.md)) |
| **Electron** | Two halves and a mass. Nothing left over, so it can stand alone | A place in the sketch. It has no joint, and nothing says what it is made of, if anything |
| **Light** | A ripple in the links, without mass and with two polarizations. At filters it does on average what the quantum note says, its energy comes in equal steps, and one such piece does not set off two detectors. All of it **known** ([pair-force](../tools/pair-force/README.md)). Apart from that, the null pairs of the older sketch | Whether the ripple leaves the mirror mark of the quantum note (E3). Why one detector goes off and not the other (Q4). A link to the null pairs |

## The guesses

### Matter

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| A1 | Matter is what no renaming removes, and the first such thing is a loop | Open | Turns on a tree can all be renamed away, and turns round a loop cannot | A thing that is there and has no loop in it. The electron is the one to try | Say what loop an electron is, or say that it has none |
| A2 | A quark's third of a turn and its two halves come from one graph | Open | Both are loops of one + and one × | A proof that no graph with both keeps the two apart as nature does | Look for the smallest graph that has both |
| A3 | The proton is three quarks at one joint | Leaning for | Three ends held still act more and more like lines that meet, from about 0.6 fm | Energies at larger sizes that go back to separate pulls | Nothing soon: the large sizes are slow to run |
| A4 | The -1 round the three lines does something in a real proton | Open | It is there for any lengths and directions ([Star.lean](../AlgebraicPhysics/Star.lean)) | Energies that are the same with and without it | Say what it would change. Until then it cannot be tested |
| A5 | One kind of joint keeps quarks apart in a proton and keeps electrons apart in a chair | In trouble | Both change sign when two are swapped | The joint is about the three ports of quarks, and electrons have no such ports | Find a sign for two electrons that does not use the joint of quarks |
| A6 | The count of quarks is kept because names are not facts | Open | The quantum side already takes any turn of a pair as only a name (Q5) | A quark's number that cannot be held as such a pair. See also clash 1 | Try to write a quark's number as the turn of a pair at a port |
| A7 | Thirds of a charge come from a pattern that repeats every three | Open | Walls on a ring get thirds from whole electrons ([crystal](../tools/crystal/README.md)) | The 3 was chosen, and a count of quarks is missing there | Only with a reason for the 3 |

### Do constraints have a physical presence?

This is two guesses, and they did not do equally well.

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| B1 | A constraint is a small object with a place and a shape: a point for the joint, strings for the lines | Dropped | | Tried. A proton 2.4 times too heavy and half as wide ([ProtonSize.py](../tools/pair-force/ProtonSize.py)). The calculation was a quick one, with a round cloud for the quarks, so it sinks this version and not every version | |
| B2 | The links hold energy, and that energy is spread out and has a size | Leaning for, and **known** | On the grid most of the proton's mass belongs to no quark. The same kind of quarks with spread out links give a mass much nearer to the real one | Energy between two held ends that does not gather between them | Map it: hold two ends still and measure the energy of every square around them. That gives the shape and the width of a line |

So the idea was not a dead end, but the picture was wrong. What has presence is not the constraint as an object. It is the energy held by the links around it.

### Electromagnetism

| | Guess | Status | What speaks for it | What would sink it | Next |
|---|---|---|---|---|---|
| E1 | The electric and the strong force follow one rule. They differ only in what a turn acts on: a single number, or a triple | Leaning for, and **known**. It was run and passed: with single numbers the pull fades when `b` is above about 1.01 ([pair-force](../tools/pair-force/README.md)) | The same rule gives both pulls. But below 1.01 the pull lasts for single numbers too, so `b` has to be on the right side | It could have been sunk by a pull that never fades, for every `b` | Say why `b` is above 1.01 for single numbers |
| E3 | The light of the quantum note is this ripple | Leaning for, and **known** physics so far. At filters made of links it does the same on average. Its energy comes in equal steps that nobody put in, and one such piece does not set off two detectors ([pair-force](../tools/pair-force/README.md)) | The ripple has exactly two directions, both across its path, as polarization needs | The marks that light leaves in the quantum note, and how they cancel at a join, not being there for the ripple | Send the ripple past a join of a + and a ×, and see if it leaves the mirror mark that G8 assumes |
| E2 | Proton and electron match exactly because nothing else is consistent | Leaning for. **Known** in physics | Each electron carries -3 times the label of a quark, which follows from the list of particles and a known rule of consistency, with no charge put in ([Anomaly.lean](../AlgebraicPhysics/Anomaly.lean)). With one more bit, up or down, taken from nature, hydrogen adds to zero (`hydrogen_neutral`, [Occupancy.lean](../AlgebraicPhysics/Occupancy.lean)) | A reason of our own that gives another number | Say what that consistency is in terms of + and ×. The sketch page calls this match unexplained and should point here |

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

1. **What is counted.** A6 keeps the number of quarks by itself. The older work on charges has only one count that treats both halves alike, in which an electron stands for -3 quarks. With that alone a proton could turn into an antielectron, and nobody has ever seen one do so. **Eased:** a neutron's decay fits both. If only ninths of a turn of all quarks are names, quarks can vanish only nine at a time. That is enough for all that has been seen, and the known theory keeps it too ([neutron](../tools/neutron/README.md)). A6 then asks for less. Why ninths is open.
2. **Whether links carry it.** In the older work, links carry a turn for that same label. If every turn is free at every place, that should give one more force between lumps of matter, and none is seen. **Perhaps eased, by the same step:** turns in whole ninths, or in the twelfths of the older links, have a smallest step, and give no such force if `b` is large enough. In a middle range of `b` they would. Not run.
3. **Two sources of 1/distance².** Gravity gets it from a hidden direction, and E1 gets it from turns on links. Steps along the hidden direction also give forces like those of a magnet on a charge. Either the two are related, or one of them is an accident of the setting.

4. **Whether empty space has loops.** The sketch says it is a tree, where every turn can be renamed away. But light is a ripple in turns, and it crosses empty space. So empty space would have to have loops that leave nothing over, and light would be a small leftover passed along. The sketch page still has the tree.

## What to do first

Chosen for how much an answer would change, and how soon it can be had.

1. **B2, the shape of a line.** It answers the question about physical presence with a picture.
2. **F1, how far light bends.** The only one here with a measured number waiting at the end.
3. **E3, the mark of the ripple.** It would put light's rules in the quantum note (G8) on the links. How to write a + and a × as links has to come first.

## How to use it

* A guess that cannot say what would sink it is not ready. A4 is the one in the list now.
* When a test is run, write down beforehand what each answer would mean.
* When a guess becomes a result, move it to the results page and take it off this one. What it needed goes on the assumptions list.
* When it fails, keep the row and say how.
