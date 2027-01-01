# A neutron's decay, in + and ×

A neutron turns into a proton, an electron and something that is hard to see. Here the counts on both sides are written as constraints and given to [cott-ledger](https://github.com/sibarum/cott-ledger), which says what follows.

Run `sh run.sh`, a few seconds, with `cott-ledger` built beside this repository. Sessions: `1-missing.txt` to `6-names.txt`. Answers: [results.txt](results.txt). What was expected is in [expected.txt](expected.txt), written before the first run. All of it came out as expected.

**All the numbers of the particles are typed in from nature.** So this checks whether our counts fit together. It does not explain them.

## Something is missing, and the ledger says what

Write a down turning into an up and an electron, and ask for the missing piece `x`:

| What is counted | neutron | proton | electron | so `x` is |
|---|---|---|---|---|
| electric charge | 0 | 1 | -1 | 0 |
| quarks | 3 | 3 | 0 | 0 |
| the turn left over, in thirds | none | none | none | none |
| sign when turned all the way round | -1 | -1 | -1 | **-1** |
| the older label, where a quark is 1 and an electron -3 | 3 | 3 | -3 | **3** |

No charge, not made of quarks, able to stand alone, and with the sign of a single piece of matter. That is an antineutrino. The sign alone is enough to show that a proton and an electron cannot be all. This is the argument, in other words, by which Pauli proposed it in 1930.

**The sign is carried off.** The charge turns of a down and an up, `(-1)^(-1/3)` and `(-1)^(2/3)`, differ by exactly -1. The electron's is -1. The third left over is the same in both quarks, so it does not take part.

## It needs room

* **If an up and a down weigh the same, a neutron cannot decay.** It then weighs as much as a proton, and the ledger rejects any mass for the electron. All our mass runs have ends that weigh the same. So the difference between the two has to be put in, or found. In nature the down is heavier, and the electric part works the other way ([Borsanyi and others](https://arxiv.org/abs/1406.4088)).
* **With two pieces the electron would have one energy**, 0.781 MeV of motion. With three it can have any up to about that. Nature shows the spread.

## Does the decay need quarks to be counted alone?

**No.** Give quarks a label `q` and the electron and neutrino a label `l`, and the decay balances whatever the two are. Asked whether a proton can turn into an antielectron, the ledger answers *not settled*. If it can, then `l = -3 q`, which is the older label. So the older label is exactly what is left when protons may vanish in that way.

What settles it is what never happens. Nobody has seen a proton turn into an antielectron and a pion, and it would take longer than 2.4 x 10^34 years on average ([Super-Kamiokande](https://par.nsf.gov/servlets/purl/10273203)).

## How much of a turn has to be a name?

[Counting.lean](../../AlgebraicPhysics/Counting.lean) has two cases: if thirds of a turn of all quarks are only names, quarks can vanish by threes, and if every turn is, they cannot vanish at all. There is something between. By `part_keeps`, if an n-th of a turn is a name, they can vanish only by `n`:

| Names are turns by | proton into antielectron, 3 quarks | two neutrons into light, 6 | 9 quarks at once |
|---|---|---|---|
| a third | allowed | allowed | allowed |
| a sixth | never | allowed | allowed only by 18 |
| a ninth | never | never | allowed |
| anything | never | never | never |

**A ninth is enough for everything that has been seen.** It is also what the known theory keeps exactly: there, quarks can vanish nine at a time, three for each of the three families, together with three of the electron kind. That is from memory and was not looked up. It has never been seen and would be extremely rare.

This eases one of our [clashes](../../docs/guesses.md#where-our-guesses-clash), and may help with a second:

* The older work calls a separate count of quarks an extra rule, because the known theory does not keep it. It does keep this weaker one.
* If every turn were a name at every place, and links carried it, there should be one more force that fades with distance. Turns in whole ninths have a smallest step, so when `b` is large enough there is no light ripple and no such force. In a middle range of `b` such turns act as if they were smooth, and the force would be back. That is known for links of this kind, from memory. We have not run it.

**Nothing says why it would be ninths.** Three ends at a joint, times three families, and the families are not explained.
