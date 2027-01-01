# Can this record be retired?

A signal meets records, and turns in between. Can the last meeting with record `0` (A) use a fresh record instead? This program reads circuits and answers. The question, the input format and the benchmark are from Richard Goodman (Apoth3osis).

| Answer | Meaning |
| --- | --- |
| `RETIRE` | no test can tell the difference, also with a reference |
| `KEEP_LOCAL` | a test of the signal alone can |
| `KEEP_JOINT` | only a test with a reference can |

The answers are proved ([`RetireProof.lean`](../../Distinctions/RetireProof.lean)) for the same code that runs ([`Retire.lean`](../../Distinctions/Retire.lean)).

## Use

```sh
lake build retire
.lake/build/bin/retire < circuits.jsonl > answers.txt
```

One circuit per line:

```json
{"meetings":[0,1,0,2,1,0,2],"signal":[[1,0],[1,0],[1,0],[1,0],[1,0],[1,1]],"spins":[[1,0],[1,0],[1,1],[1,0]]}
```

The signal turns once between meetings. A record turns right after each meeting that is not its last, and `spins` has those turns in order. A turn is a pair of whole numbers, not `(0, 0)`. All records start blank, and nobody looks at them.

* `--explain` gives a test that shows the difference. For the circuit above: `{"gap":"-1/2","input":"00+11","outcome":"same or opposite","verdict":"KEEP_JOINT"}`. The gap is the chance with A used again minus the chance with a fresh record.
* `--stats` writes the largest number of terms to standard error.
* `--any` allows any number of meetings with each record, and asks about the **last** one with record `0`. Without it, record `0` must be met three times and the others once or twice. The proof covers both.

Input that is not a circuit stops the program with exit code 1 and the line number. The answers before it are still written.

## Circuits with a list of gates

For circuits as a designer draws them, a line can hold gates instead of meetings:

```json
{"gates":[["h",0],["cx",0,1],["t",1],["h",0],["cx",0,1]],"record":1}
```

Wire `0` is the signal. All other wires are records that start at 0 and are not looked at. `record` is the one to replace, and `from` is the number of the gate (counted from 0) from which on a fresh one is used. Without `from` it is the last gate that joins the record to another wire.

Gates: `id`, `h`, `x`, `y`, `z`, `s`, `sdg`, `t`, `tdg` with a wire, `turn` with a wire and two whole numbers, and `cx`, `cz`, `swap` with any two wires. `cx` has the control first. There is no measurement, no reset and no gate with other angles, and only one signal wire.

**Here there are two answers, `RETIRE` and `KEEP`.** These gates are complex, so the tests are too. Then whatever a reference can show, the signal alone can show as well (`jointly_alone` in [`RetireGatesProof.lean`](../../Distinctions/RetireGatesProof.lean)). A circuit that is `KEEP_JOINT` for real tests is `KEEP` here.

`--explain` answers the line above with `{"about":"-0.353553","gap":"(0-1*sqrt2)/4","input":"0","outcome":"+i","verdict":"KEEP"}`. The inputs are `0`, `1`, `+`, `-`, `+i` and `-i`, the outcomes `0`, `+` and `+i`. The gap is exact, and `about` is only for reading.

`as_gates.py` rewrites circuits of meetings and turns in this form.

## How it works

A test at the end is followed back to the start, as a sum of terms. A term says for the signal, and for each record that is open, whether it is flipped and whether it is signed. A record is open from its first meeting to its last. Only the difference of the two
circuits is followed: at the last meeting with A it is exactly the terms in which the signal is flipped.

**The number of terms depends on how many records are open at once, not on the length.** With `k` other records open, each met twice, it is at most `15 · 2^k`: each is flipped or not, the signal and A have at most 10 combinations, and a record that just turned has a third possibility. That is an argument on paper, not in Lean. So:

* at a fixed number of open records, the steps grow with the length. The whole numbers grow too, so the time grows a bit faster in the end;
* each further open record doubles the work. It is not known here whether that can be avoided.

## Results

`python tools/record-reuse/measure.py .lake/build/bin/retire`, on Windows 11, the best of 3 runs of the whole process. About 40 ms and 31 MB of each is the start of the program.

| Benchmark | Circuits | Meetings | Time | Peak memory | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: |
| grid | 59,049 | 7 | 1,003 ms | 31 MB | 0 |
| scale4 | 48 | 11 | 40 ms | 31 MB | 0 |
| scale8 | 48 | 19 | 41 ms | 31 MB | 0 |
| scale16 | 48 | 35 | 45 ms | 31 MB | 0 |
| scale32 | 48 | 67 | 52 ms | 31 MB | 0 |
| scale64 | 48 | 131 | 67 ms | 31 MB | 0 |

Longer chains of the same form, 8 circuits each:

| Meetings | Time | Peak memory | Terms |
| ---: | ---: | ---: | ---: |
| 515 | 116 ms | 32 MB | 27 |
| 1,027 | 210 ms | 33 MB | 27 |
| 2,051 | 444 ms | 34 MB | 27 |
| 4,099 | 1,137 ms | 38 MB | 27 |

One circuit with many others open at once:

| Others open | Time | Peak memory | Terms |
| ---: | ---: | ---: | ---: |
| 6 | 41 ms | 31 MB | 144 |
| 10 | 51 ms | 32 MB | 2,304 |
| 12 | 75 ms | 33 MB | 9,216 |
| 14 | 175 ms | 37 MB | 36,864 |

With two H and two T gates on the signal between meetings, and on a record after each meeting that is not its last, 8 circuits each:

| Meetings | Time | Peak memory | Terms |
| ---: | ---: | ---: | ---: |
| 131 | 455 ms | 32 MB | 56 |
| 515 | 2,197 ms | 34 MB | 56 |
| 2,051 | 9,864 ms | 37 MB | 56 |

With 10 others open at once, one such circuit has 4,096 terms and takes 84 ms. The worst case for a list of gates is `4 · 4^k` terms with `k` records open, when records are joined to each other.

`check_gates.py` does the same as `check.py` for lists of gates, in exact numbers: 20,000 random circuits with up to 5 records, gates between any wires, and any place to change (seeds 1 to 4). No wrong answer and no wrong gap. The whole benchmark, rewritten with `as_gates.py`, has the same `RETIRE` answers.

`check.py` compares with a full calculation that lists every history of the records and shares no code with the program: 24,000 random circuits with up to 7 records in any order (seeds 1 to 4), no wrong answer and no wrong gap.

`joint_turns.py`: the gap of "same or opposite" did not change in any of 1,500 circuits when all signal turns outside the stretch between the first two meetings with A were changed, and A's first turn. When those inside were changed, it did in 212. **Not proved.**

## What is not proved

* For meetings and turns: that every circuit of the right form is accepted. What is accepted is the circuit that was given (`ready_spec`). For lists of gates this is proved (`answers_iff`).
* The reading of the text and the writing of the answer (`Checker.lean`), which also writes `cz` and `swap` with the other gates, and the Lean compiler.
* Time and memory.
* That the record in a real design is blank at the start and private. The program cannot see that.

`lake env lean tools/record-reuse/Axioms.lean` lists the axioms: only the three standard ones of Lean.
