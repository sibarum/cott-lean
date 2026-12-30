# A nuclear-type force from turns on links, with a real scale

**Turns on links that act on pairs give a force that holds two charges together and does not fall off with distance.** One measured number fixes the size of a step. A second number, not fitted,
then comes out as published.

Program: [PairForce.java](PairForce.java), about 10 seconds. All numbers: [results.txt](results.txt). The expected values are at the top of the program and were written before the first run, from
memory of published work. Nothing was changed after it.

**What is on the grid:** four directions, a unit quaternion on every link, and one rule: links are likelier the smaller the turn round each unit square. **One number is put in**, `b`, how strongly.
No charge, size, pull or temperature is put in.

| | b = 2.2 | 2.3 | 2.4 |
|---|---|---|---|
| mean cosine of a unit square | 0.5691 | 0.6022 | 0.6302 |
| published | 0.569 | 0.602 | 0.630 |
| sqrt(K), K the lasting pull, per step | 0.479 +- 0.013 | 0.375 +- 0.004 | 0.269 +- 0.003 |
| published | 0.47 | 0.37 | 0.27 |

**The pull lets go when warm**, at b = 2.30 for 4 steps of time (published 2.30) and between 2.36 and 2.38 for 5 (published 2.37).

## The scale

- **Set:** sqrt(K) = 440 MeV, the measured pull between quarks. That is a force of about 1.6 x 10^5 newtons, the weight of 16 tonnes. A step is then 0.21, 0.17 and 0.12 fm at the three `b`.
- **Checked:** the temperature at which it lets go, over sqrt(K), is 0.67 to 0.69 with 4 steps and 0.68 to 0.70 with 5. So it does not depend on the grid. Published: about 0.70. That is 290 to 310 MeV.
- **A large number from an ordinary one.** The step shrinks exponentially as `b` grows. By the leading formula it would be the Planck length at b of about 19, a strength of about 1/60.
  This is worked out and not simulated.

## What this is not

- **Known physics**: SU(2) lattice gauge theory. It checks that the setting, turns on links and only loops counting, does what it should.
- **Not the strong force itself**, which acts on triples (see below) and has quarks. Without quarks, triples let go near 270 MeV, and with them near 155. So a scale taken from here is right to a factor of about 2.
- **No neutron.** The mass of the neutron is about twice sqrt(K), and nothing here says so.
- Why the rule about squares, and why `b` has the value it has, are open.

# The same with triples: the strong force without quarks

**It works the same way, and the second number again comes out near the published one, 2 to 5% low.** Program: [TripleForce.java](TripleForce.java), about 90 seconds. All numbers:
[triple-results.txt](triple-results.txt). Expected values are at the top of the program, written before the first run from memory. Nothing was changed after it.

| | b = 5.7 | 5.8 | 5.9 |
|---|---|---|---|
| a third of the trace of a unit square | 0.5495 | 0.5677 | 0.5820 |
| published | 0.549 | 0.568 | 0.582 |
| sqrt(K), per step | 0.402 +- 0.003 | 0.333 +- 0.003 | 0.274 +- 0.002 |
| published | 0.39 | 0.32 | 0.26 |

- **The pull lets go** at b = 5.69 for 4 steps of time (published 5.69) and about 5.80 for 5 (published 5.80).
- **Set:** sqrt(K) = 440 MeV makes a step 0.18, 0.15 and 0.12 fm.
- **Checked:** the temperature over sqrt(K) is 0.61 to 0.62 with 4 steps and 0.60 with 5, against about 0.63 published. That is 264 to 273 MeV, against about 280.
- The pull comes out 3 to 5% high, more than its quoted error. The likely cause is the simple fit over 2 to 5 steps. That has not been checked.

**What carries over.** The scale: one step in fm, from one measured number, good to about 5% within this setting. **What does not:** quarks are missing, and with them the temperature is near 155 MeV. So
there is still no neutron, and nothing here gives its mass or how hard two neutrons push each other apart.
