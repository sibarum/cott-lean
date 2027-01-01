# What we assume

Part of the [cott-lean documentation](../README.md#documentation).

The [results page](https://sibarum.github.io/research/results.html) goes from a result to what it assumes. This page goes the other way: from an assumption to where it stands. Read the open ones whenever something new turns up.

* **Open**: nothing explains it yet.
* **Partly**: explained in some cases. The last column says which are left.
* **Settled**: it follows from something plainer, which is named. The plainer thing may be open itself.
* **Choice**: picked to make a question small enough to answer. Nobody claims nature picked it.
* **Borrowed**: known physics, put in as it is.

**Rests on it** counts the results that name the assumption, and after the slash also those that take it over from another result ("everything the squared rule assumes"). Counted on 31 December 2026, when the page had 109 results.

## Open, under the squared rule

These are the eight assumptions of `squared_rule_of_written_times` ([Record.lean](../Distinctions/Record.lean)). Much of the quantum note stands on them, so settling one of these counts most.

| | Assumption | Rests on it | What is known |
|---|---|---|---|
| Q1 | Ports hold real numbers | 21 / 34 | Fractions are enough in [Fractions.lean](../CliffordMachine/Fractions.lean), from other assumptions. Some loops need `i` instead, see S10 |
| Q2 | Relations that share a port hold together when some value there fits both | 11 / 22 | Not enough once a loop closes, see S4 |
| Q3 | What the graph settles never occurs | 9 / 20 | Includes the older "a reading of 0 never occurs", see S1 |
| Q4 | Exactly one of a value and its opposite occurs | 12 / 22 | The odds of each are known. Why one is seen, and which, is not |
| Q5 | Renaming the values changes no odds, if opposites stay opposites. Names are not facts | 7 / 18 | Does a lot of work: it also settles S4. What an opposite is, is P1 |
| Q6 | A value found at a port acts as a port that holds it | 5 / 14 | |
| Q7 | What is written is not changed by what comes later, and the odds belong to what the graph says, not to how it was built | 2 / 11 | Two assumptions, always used together. Neither is enough alone ([Histories.lean](../Distinctions/Histories.lean)) |
| Q8 | One `×` can be joined to the near end and asked | 1 / 9 | A plain `+` cannot, if `×` can (`no_plus`) |

## Open, about graphs and turns

| | Assumption | Rests on it | What is known |
|---|---|---|---|
| G1 | There is an open loop at all | the reason for `i` | If there is one that is not a mirror, `i` is forced (S10). Why there is one is not known |
| G2 | How large the turn in a link is | 2 / 3 | Neither the hexagon grid nor its holding together fixes it. With whole numbers only some sizes are possible ([TurnSize.lean](../Distinctions/TurnSize.lean)) |
| G3 | The numbers in a link are whole | 2 | With whole numbers only, the count of links had not settled at 15 units |
| G4 | Every graph is equally likely, and links that do not keep opposites or have loops in them are left out | 2 / 3 | The odds change with the links that are allowed. About 60% of the links without loops do not keep opposites, and nothing says why they would not occur ([join-grid](../tools/join-grid/README.md)) |
| G5 | A finished grid is weighted by the square of its number, as if every join had closed as "same" | 1 / 2 | With it, a graph of links of the four ways that has an open loop weighs 0, whatever its shape (`open_loop`, [HiddenTurns.lean](../Distinctions/HiddenTurns.lean)). Counting the values that fit instead leaves ends in about 46% of the hexagons |
| G6 | A filter's step can be asked also when its record is in use, and either end can be asked first | 2 / 4 and 4 / 6 | Two assumptions. One `×` alone (Q8) needs neither |
| G7 | Mixtures of distinctions are distinctions | 3 | It settles S8 |
| G8 | Light takes all its routes with equal strength, in by one port of a × and out by another, and meets each port once. Its mark keeps sizes and leaves no lasting record. Nothing else records the route, and joined ports stay in the way in which they closed | 2 | Five assumptions. That the mark is the mirror follows if it leaves no record at a node (`only_mirror`, [OnlyMirror.lean](../Distinctions/OnlyMirror.lean)). That light "keeps no record" is no longer one: the port is the record, and the marks on the two ports of a join cancel (`both_ports`, [Passing.lean](../Distinctions/Passing.lean)). With them, a turned link on a route is felt by any light that comes after the joins have closed ([join-grid](../tools/join-grid/README.md)). **Gap:** the joins undo the record of a crossed mirror, whenever the light comes (`any_time`, [ManyRoutes.lean](../Distinctions/ManyRoutes.lean)), and it gets a random sign from each loop. It is weaker by the number of routes (`random_signs`), so with only two routes it is not ruled out |
| G9 | Whether the defects near an atom stay where they are, and how many routes a decay has | 1 | If they stay, a sample's half-life gets longer with age. Manganese-56 rules that out for 3 to 46 equal routes with eighths on 0.06% of links, if a beta decay has routes like light ([join-grid](../tools/join-grid/README.md)). **Limit from light:** it interferes over kilometers, so in empty space links are long or eighths far rarer than counted |

## Open, about pulls and matter

| | Assumption | Rests on it | What is known |
|---|---|---|---|
| M1 | `b` has the value we picked. It sets the size of a step, and every mass moves with it | 1 / 6 | One measured number turns steps into fm. Picked before any mass was measured. With turns on single numbers it sets the strength of the electric pull, which fades only if `b` is above about 1.01 ([pair-force](../tools/pair-force/README.md)) |
| M2 | Small turns round a unit square are likelier | with M1 | That only loops can count follows from Q5. That small turns are likelier does not |
| M3 | Turns act on triples | 4 / 7 | Gives ends that stand alone in threes ([Defects.lean](../AlgebraicPhysics/Defects.lean)). Why three is not known |
| M4 | What an end is: its mass, its spin and its kind | 1 / 3 | As the mass of the ends goes towards 0 the proton keeps most of its own. Ends with none at all were not run |
| M5 | The quark charges are 2/3 and -1/3 | 1 | **Hint:** walls on a ring that repeats every 3 get these numbers from whole electrons ([crystal](../tools/crystal/README.md)). The repeat of 3 comes from how full the ring is, which was chosen, and the pull that holds three walls together was put in by hand. With that pull the thirds are no longer exact, and with one spin a wall of 2/3 splits into two of 1/3. With both spins, 2/3 and -1/3 are two kinds that stay whole, but only the second has the spin of a quark |
| M6 | A quark's two halves are coupled by a number `m` | 1 | **Hint:** in graphene `m` is a difference between two kinds of node. But there motion couples the halves, and `m` sets them apart |
| M7 | A joint is the determinant of three ports | 1 | A turn of all three quarks multiplies it by the joint of the turn |
| M8 | A step takes its total in ticks | 2 / 3 | Kepler's law and the 1/distance² pull depend on it |
| M9 | Steps include none of the shared turn | 2 / 3 | |
| M10 | A source restarts its count every tick | 2 / 3 | Without it the field does not last |
| M11 | Pulls of many atoms add, as a sum or as an average | 3 | The two cannot be told apart while the number of atoms in view stays the same |
| M12 | Turning all quarks of a graph at once, by any angle, is only a new name. This is the same as: the number of quarks less the number of antiquarks never changes | the proton and neutron | The two say the same (`all_iff`, [Counting.lean](../AlgebraicPhysics/Counting.lean)). **Less is enough:** if ninths of a turn are names, quarks can vanish only by nines, which fits all that has been seen ([neutron](../tools/neutron/README.md)). The sketch allows only names whose own joint is 1. Then only thirds count, and two quarks can become an antiquark. The walls in [crystal](../tools/crystal/README.md) do just that. **Hint:** Q5 already allows any angle, but for a pair at one port |
| M13 | A tick of weight on the grid stands for a tick of ordinary time | every mass and energy from the grid | The standard reading, used all along and not named here before. With it the energy of a wave comes in equal steps ([pair-force](../tools/pair-force/README.md)). Why time would work so is not known |

## Partly settled

| | Assumption | Settled for | Left open |
|---|---|---|---|
| P1 | The opposite of `p/q` is `-q/p` | A graph with the loop of 0 and 1: that loop keeps this opposite and no other ([Probes.lean](../Distinctions/Probes.lean)) | Why all loops would keep one opposite, and why an opposite is a step that gives -1 when done twice |
| P2 | There is a -1 between two routes. Three results take it as given | Something of the mirror kind on a grid of joins, where closing loops leaves it ([LeftBehind.lean](../Distinctions/LeftBehind.lean), [join-grid](../tools/join-grid/README.md)) | It needs links with a turn in them (G2), and joins that close in any way, read or not. It also needs G8, and light that comes after the joins have closed, or meets only the joined ports. If all joins close as "same" (G5) and links of the four ways reach every node, nothing outside can tell where a turn sits (`hidden`, [HiddenTurns.lean](../Distinctions/HiddenTurns.lean)). The atom in [Decay.lean](../Distinctions/Decay.lean) is not placed on such a grid |
| P3 | Relations are tables of pairs | Graphs without loops, from Q2 (`tree_table` in [Chains.lean](../Distinctions/Chains.lean)) | Graphs with loops: there is one that no table fits (`loop_no_table`) |
| P4 | Two routes add | Real numbers in the ports, two meetings with one filter ([TwoRoutes.lean](../Distinctions/TwoRoutes.lean)) | `i` in the ports, and the several ends in Decay.lean |
| P5 | The squared rule, where a result simply takes it | Two answers at a shared port, from Q1 to Q8 | More than two answers |

## Settled

Some results still name these, because they were proved before the reason was found.

| | Assumption | Follows from | Where |
|---|---|---|---|
| S1 | A reading of 0 never occurs | The port rules something out, and the same step at both ends keeps what never occurs | `zero_never`, [Never.lean](../Distinctions/Never.lean) |
| S2 | The odds belong to the relation, and an outcome counts as what it says | The same relation has the same odds | [Same.lean](../Distinctions/Same.lean) |
| S3 | Tables are joined by multiplying and adding | Q2, P3 and S4 | `chain_forced` and `loop_forced`, [Joining.lean](../Distinctions/Joining.lean) |
| S4 | A closed loop reads 0 when it returns after two rounds but not one | Names are not facts (Q5), closing a loop leaves a table (P3), and at least one other port is open | `closing_forced`, [Closing.lean](../Distinctions/Closing.lean). 7 / 9 results still name it |
| S5 | Three outcomes make up one question | Q4, used twice, and Q6 | `asks_of_forks`, [TwoAnswers.lean](../Distinctions/TwoAnswers.lean) |
| S6 | Some number `s` leaves the far end as it was | First from steps that can be undone, then not needed at all, from Q8 | [Undoing.lean](../Distinctions/Undoing.lean), [Record.lean](../Distinctions/Record.lean) |
| S7 | Nothing done at the near end reaches the far end (no messages) | Q7, with the rest of the list | `quiet_of_written`, [Histories.lean](../Distinctions/Histories.lean) |
| S8 | Perpendicular distinctions flip sign when swapped | `a`, `b` and `(3a + 4b)/5` are all distinctions, a case of G7 | Worked out in cott-ledger |
| S9 | Averages add | Not proved, but no longer needed: Q1 to Q8 give the squared rule without it | [Record.lean](../Distinctions/Record.lean) |
| S10 | A loop that no fraction fits is kept as a new number | The graph holds together and all probes agree on odds, once it has such a loop (G1) | `real_closed`, [OneGraph.lean](../Distinctions/OneGraph.lean) |

## Choices

| Choice | Used in |
|---|---|
| A hexagon grid, a square grid, or a ring, and its size | join-grid, crystal, pair-force |
| How full the ring is, one spin, and electrons that do not repel each other | crystal |
| Links that do not feel the ends | the masses in pair-force. Published masses that leave this out are within 11% of the measured ones |
| One of the three patterns is slightly cheaper, which gives walls their pull | crystal, `Pull.py` |
| Ends held still | the first run of three ends in pair-force |
| A light that has a fresh record in every tick, and how far its pair turns | Decay.lean |
| Each atom of a lump has its own independent orientation | count-field |

## Borrowed from known physics

| What | Used in |
|---|---|
| No two electrons share a state | crystal. Nothing in our own rules gives this yet |
| The hop `t` and the spacing of graphene | crystal, only to turn a speed into m/s |
| The standard hop with its added term, four spin parts to an end | the masses in pair-force |
| Each hop grows with the electrons that share it, at a cost | crystal, for walls that form by themselves |
| Ordinary quantum states, and optics in which polarization and path interfere | the swapping and extra-path results |

## Tried, and did not work

So that nobody tries them again without a new idea.

* `i` from turns about two axes at one port: no value fits both loops ([OneGraph.lean](../Distinctions/OneGraph.lean)).
* The size of the turn (G2) from the grid, or from its holding together ([TurnSize.lean](../Distinctions/TurnSize.lean)).
* Odds for the turn from counting one form of link: about 9% eighths for `+ × +`, but under 0.1% over all links without loops ([join-grid](../tools/join-grid/README.md)).
* Few routes for a decay, with defects that stay put and are as common as counted: the half-life of manganese-56 does not get longer with age ([join-grid](../tools/join-grid/README.md)).
* Ruling out light with the crossed mirror because the graph is still growing: when the light comes makes no difference ([ManyRoutes.lean](../Distinctions/ManyRoutes.lean)).
* A turn hidden in a joined grid that acts from where it sits: its place cannot be seen from outside ([HiddenTurns.lean](../Distinctions/HiddenTurns.lean)).
* A least cost for a defect from smooth turns: there is none ([Defects.lean](../AlgebraicPhysics/Defects.lean)).
* A pull that adds, from the steps of many atoms on one link ([two-atoms](../tools/two-atoms/README.md)).
* A count of quarks (M12) from the joint alone, or from the thirds of a turn: both forget every third one ([Counting.lean](../AlgebraicPhysics/Counting.lean)).

## When something new turns up

1. Read the **open** and **partly** rows. Does the result explain one, or only give the same number? The same number is a **hint**, and is written as one.
2. If it explains one, move the row to **settled** and say what it follows from.
3. Add whatever the new result assumes that is not here yet.
4. If it fails to explain one, add a line under **tried**.

This list holds only what we noticed. An assumption nobody has spotted is not on it.
