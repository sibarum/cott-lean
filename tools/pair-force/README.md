# A nuclear-type force from turns on links, with a real scale

**Turns on links that act on pairs give a force that holds two charges together and does not fall off with distance.** One measured number fixes the size of a step. A second number, not fitted,
then comes out as published.

Program: [PairForce.java](PairForce.java), about 10 seconds. All numbers: [results.txt](results.txt). The expected values are at the top of the program and were written before the first run, from
memory of published work. Nothing was changed after it. The published values below were looked up afterwards and replace the remembered ones; see [Sources](#sources).

**What is on the grid:** four directions, a unit quaternion on every link, and one rule: links are likelier the smaller the turn round each unit square. **One number is put in**, `b`, how strongly.
No charge, size, pull or temperature is put in.

| | b = 2.2 | 2.3 | 2.4 |
|---|---|---|---|
| mean cosine of a unit square | 0.5691 | 0.6022 | 0.6302 |
| published | 0.569, no source found | 0.602, no source found | 0.630 [1] |
| sqrt(K), K the lasting pull, per step | 0.479 +- 0.013 | 0.375 +- 0.004 | 0.269 +- 0.003 |
| published [2] | 0.467 | 0.369 | 0.266 to 0.269 |

**The pull lets go when warm**, at b = 2.30 for 4 steps of time (published 2.299 [3]) and between 2.36 and 2.38 for 5 (published 2.371 [3]).

## The scale

- **Set:** sqrt(K) = 440 MeV, the usual value for the pull between quarks. It is an estimate from the masses of light particles, and a review [4] gives about 430. That is a force of about 1.6 x 10^5 newtons, the weight of 16 tonnes. A step is then 0.21, 0.17 and 0.12 fm at the three `b`.
- **Checked:** the temperature at which it lets go, over sqrt(K), is 0.67 to 0.69 with 4 steps and 0.68 to 0.70 with 5. That is 290 to 310 MeV.
  Published [3]: 0.682 with 4 steps, 0.692 with 5, and 0.709 for ever finer grids.
- **A large number from an ordinary one.** The step shrinks exponentially as `b` grows. By the leading formula it would be the Planck length at b of about 19, a strength of about 1/60.
  This is worked out and not simulated.

## What this is not

- **Known physics**: SU(2) lattice gauge theory. It checks that the setting, turns on links and only loops counting, does what it should.
- **Not the strong force itself**, which acts on triples (see below) and has quarks. Without quarks, triples let go near 270 MeV, and with them near 155 [5]. So a scale taken from here is right to a factor of about 2.
- **No neutron.** The mass of the neutron is about twice sqrt(K), and nothing here says so.
- Why the rule about squares, and why `b` has the value it has, are open.

# The same with triples: the strong force without quarks

**It works the same way, and the second number again comes out near the published ones, 1 to 7% low.** Program: [TripleForce.java](TripleForce.java), about 90 seconds. All numbers:
[triple-results.txt](triple-results.txt). Expected values are at the top of the program, written before the first run from memory. Nothing was changed after it.

| | b = 5.7 | 5.8 | 5.9 |
|---|---|---|---|
| a third of the trace of a unit square | 0.5495 | 0.5677 | 0.5820 |
| published [1, 6] | 0.549 | 0.568 | 0.582 |
| sqrt(K), per step | 0.402 +- 0.003 | 0.333 +- 0.003 | 0.274 +- 0.002 |
| published [1, 6, 7] | 0.388 to 0.410 | 0.315 to 0.330 | 0.261 to 0.270 |

- **The pull lets go** at b = 5.69 for 4 steps of time (published 5.692 [3, 8]) and about 5.80 for 5 (published 5.800 [3]).
- **Set:** sqrt(K) = 440 MeV makes a step 0.18, 0.15 and 0.12 fm.
- **Checked:** the temperature over sqrt(K) is 0.61 to 0.62 with 4 steps and 0.60 with 5, or 264 to 273 MeV.
  Published with 4 steps: 0.598 [8] and 0.630 [3]. With 5: 0.637 [3], so ours is about 6% low there. For ever finer grids: 0.629 [8] and 0.646 [3], or 277 to 284 MeV.
- The published values for the pull differ by up to 6%, more than their quoted errors. Ours is inside that range at 5.7 and about 1% above it at 5.8 and 5.9.

**What carries over.** The scale: one step in fm, from one measured number, good to about 5% within this setting. **What does not:** quarks are missing, and with them the temperature is near 155 MeV. So
there is still no neutron, and nothing here gives its mass or how hard two neutrons push each other apart.

# Sources

1. Lucini and Teper, [SU(N) gauge theories in four dimensions](https://arxiv.org/abs/hep-lat/0103027), tables 2, 7 and 8. In table 7 the row for pairs at b = 2.30 reads 0.617, not 0.602. The pull they
   give there, 0.311, does not fit the 0.369 of [2] at b = 2.3 either, so that row was not used.
2. Teper, [Glueball masses and other physical properties of SU(N) gauge theories](https://arxiv.org/abs/hep-th/9812187), table 10.
3. Lucini, Teper and Wenger, [The high temperature phase transition in SU(N) gauge theories](https://arxiv.org/abs/hep-lat/0307017), tables 4 and 6.
4. Bali, [QCD forces and heavy quark bound states](https://arxiv.org/abs/hep-ph/0001312).
5. HotQCD, [Chiral crossover in QCD at zero and non-zero chemical potentials](https://arxiv.org/abs/1812.08235): 156.5 +- 1.5 MeV.
6. Bali and Schilling, [hep-lat/9208028](https://arxiv.org/abs/hep-lat/9208028), tables 3 and 4. Table 4 gives 1 minus the unit square.
7. Edwards, Heller and Klassen, [hep-lat/9711003](https://arxiv.org/abs/hep-lat/9711003), table 2. Only b = 5.7 is used.
8. Boyd et al., [Thermodynamics of SU(3) lattice gauge theory](https://arxiv.org/abs/hep-lat/9602007), table 2 and abstract.
