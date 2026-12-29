# Zooming out: what blurs and what lies

**If a coarse link carries the turns of the fine links it is made of, every count of defects survives any zoom exactly.** If it keeps only the angle between its ends, or the average of the hands,
it loses defects and invents others. The pull of a lump treated as one node is only blurred, by about a quarter of (size / distance)^2.

Program: [Grouping.java](Grouping.java), about 20 seconds. All numbers: [results.txt](results.txt). The expectations are at the top of the program and were written before the first run. All held.

## Defects

A 256 x 256 grid of clock hands in twelfths of a turn, with defects round which the hands make a full turn. Boxes are doubled eight times. Boxes with a wrong count, mean of 20 runs, for 200
defects of both signs and 10 more plus:

| box side | boxes | with a net count | angle only | average of the hands | carried |
|---|---|---|---|---|---|
| 4 | 4096 | 203 | 89 | 128 | 0 |
| 16 | 256 | 124 | 140 | 134 | 0 |
| 64 | 16 | 14 | 14 | 14 | 0 |
| 256 | 1 | 1 | 1 | 1 | 0 |

- More boxes are wrong than have anything in them, so the first two do not only miss defects, they report ones that are not there. That is aliasing.
- Carried, opposite defects inside a box cancel and the net count shows at its edge. The 10 extra are still there at the largest scale.
- With angle only, a few boxes are already wrong at the finest scale: a link of exactly half a turn does not say which way.

## Why carried cannot fail

A coarse link is its two fine links one after the other, so the sum round a coarse box is the sum of the four boxes inside it. This holds by the way it is built, and the run only checks the program.
What the run shows is how soon the other two fail.

## Limits

- The first part has hands that turn in one plane only. For turns in space see below.
- The fine links have to be right to begin with.
- What is forgotten is everything inside a box: only its net count is kept, not how many cancelled.
- Loops of `+` and `*` constraints that hold values are not grouped here.

## Turns in space

Here the order of turns matters. Program: [SpaceTurns.java](SpaceTurns.java), numbers: [space-turns.txt](space-turns.txt), a few seconds. Expectations are at the top of the program. All three held.
A heading was corrected after the first run: the whole grid was labelled "should be 5", which forgot the balance points between the defects.

**Signs.** One box in ten is off by a minus sign, and every node has its own random orientation. Boxes read wrong, in percent:

| box side | links kept as rotations | carried as pairs, nothing else bent | links bent by 5° | by 15° |
|---|---|---|---|---|
| 1 | 10 | 0 | 0 | 0 |
| 16 | 50 | 0 | 0 | 34 |
| 128 | 55 | 0 | 30 | 55 |

- As rotations of space the sign is not there to be read. As pairs it is exact at any size, whatever the orientations, **if nothing else bends**.
- With a small turn on every link as well, those add up round a large box and drown the sign. So a sign is not a count that survives every zoom.

**Points where the directions wind round the whole sphere.** Boxes with a wrong count, on a 64 x 64 x 64 grid:

| box side | boxes | with a net count | corners only | carried on faces |
|---|---|---|---|---|
| 4 | 4096 | 80 | 19 | 0 |
| 8 | 512 | 64 | 42 | 0 |
| 16 | 64 | 28 | 30 | 0 |

- This count is exact at every zoom, if each **face** carries the area its directions sweep on the sphere. Faces add, whatever the order of turns. As in the plane, this holds by the way it is
  built.
- That area is twice the hidden shared turn picked up round the face, so it is the hidden turn that is being counted.
