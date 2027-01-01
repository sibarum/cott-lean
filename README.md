# cott-lean

Lean 4 proofs about arithmetic that keeps what ordinary arithmetic throws away, and experiments on how much
mathematics and physics can be built that way.

The repository has two parts:

- **The specification**, `CottLean`: *traction*, the number model of
  [cott-engine](https://github.com/sibarum/cott-engine), a calculator that divides by zero. The engine cites
  these theorems by name.
- **The experiments**: seven libraries beside it, each following one question. Most of the current work is in
  [`Distinctions`](Distinctions/README.md).

Every declaration in both is checked to use only Lean's standard axioms
(see [Checking the axioms](#checking-the-axioms)).

## The specification: a number is an unreduced pair

A traction is a pair `T(p, q)` that is never reduced. `T(1,2)` and `T(2,4)` are different values, `q = 0` is allowed, and
`0/0` is a value like any other. The pair is what is stored, and a ratio, a complex number or a logarithm is a way of
reading it:

| reading | formula |
|---|---|
| ratio | `Q = p / q` |
| complex number | `C = q + i·p` |
| difference, sum, product | `D = q − p`, `S = p + q`, `P = p · q` |
| logarithm | `L`: a scale in any base, and a turn |

One set of pairs carries several arithmetics, each belonging to one or more readings. `CottLean` proves what each one is,
which laws it keeps, and exactly where it loses information. [The specification](docs/specification.md) has the
notation, the main results, and what is classical and what is new.

## The experiments

| library | question | state |
|---|---|---|
| [`Distinctions`](Distinctions/README.md) | How much follows from one pair that closes two ways, `a + b` and `a * b`? | active |
| [`Ticks`](Ticks/README.md) | Can such a graph settle a little at a time, instead of being solved at once? | prototype |
| [`CliffordMachine`](CliffordMachine/README.md) | Can ordinary silicon copy the shape and the algebra of a quantum computer? | Clifford part proved; kernels tested, not proved |
| [`AlgebraicPhysics`](AlgebraicPhysics/README.md) | How far do small algebras of integers go toward known physics? | its ladder of known physics is paused at rung 1 |
| [`OrientationAlgebras`](OrientationAlgebras/README.md) | Which algebras on four integers turn 3D space with no singularity? | results proved |
| [`FlatGravity`](FlatGravity/README.md) | If gravity is slow time in flat space, why does light bend twice as much as slow clocks give? | results proved |
| [`BellCorrelations`](BellCorrelations/README.md) | What forces the cosine of two entangled spins, and what weakens it? | proofs stand; the interpretation is replaced by `CliffordMachine`'s rotors |

### Distinctions

It starts from two sides and two ways to close them, `a + b = s` and `a * b = p`, with no inputs and no outputs. What
the pair does depends on which of the four places you already know. [Arithmetic from one pair](Distinctions/docs/arithmetic-from-one-pair.md)
is the readable introduction. Some of what is proved:

- **Arithmetic.** From `0` and `1`, closing gives the counting numbers, completing gives the negatives and the fractions,
  and opening gives everything that arithmetic and square roots reach, `i` included.
- **A loop reaches what no tree can.** A graph of `+` and `×` without loops never leaves the numbers put in. One loop
  over `0` and `1` gives `i` (`Reach.lean`).
- **A paradox is an undrawn distinction.** Where two values meet at one place, drawing what is missing between them makes
  everything hold (`Undrawn.lean`).
- **Keeping what was forgotten.** Values carry what cancelled beside them, so that steps can be undone (`Residue.lean`,
  `Memory.lean`).
- **The squared rule of quantum probability**, derived for a shared port from stated assumptions about plain values
  (`Chains.lean`, `TwoAnswers.lean`, `Undoing.lean`, `EitherOrder.lean`, `Histories.lean`), and three polarizers in whole numbers from it (`Polarizers.lean`). The assumptions are listed with
  each theorem, and reasons for some of them are still open.
- **Only the match is a fact.** Readers of a device's note are forced to agree, and what they agree on is not forced. The
  light comes back only if every reading is undone (`Matches.lean`).

It also proves the methods behind [cott-ledger](https://github.com/sibarum/cott-ledger), a calculator that is told the
rules of `i` instead of having them built in. What comes next is in the [backlog](Distinctions/docs/backlog.md).

### The others, in a line or two

- **Ticks**: coordinates belong to a character and change only by its own ticks. Face-centred cubic and other lattices
  filled with valid coordinates on every walk tried.
- **CliffordMachine**: a stabilizer tableau gives every list of outcomes the same probability as the full state vector,
  for every circuit of its gates and measurements. It also holds a newer direction, an
  [entangled pair as one rotor](CliffordMachine/docs/rotors-and-bell.md).
- **AlgebraicPhysics**: [where the charge label 3(B − L) comes from](AlgebraicPhysics/docs/charges.md),
  [tessarines as spinors](AlgebraicPhysics/docs/tessarines.md) up to an exact 4D lattice index, and
  [known physics as quantum walks](AlgebraicPhysics/docs/baseline.md).

Much of the physics here is standard physics, proved or rebuilt from small pieces. Each experiment's README says what is
proved, what is assumed and what is open, and interpretation is kept in separate notes.

## Numerical studies

Programs in [`tools/`](tools) that run an idea before, or instead of, a proof. **These are measurements, not theorems.**
The latest ask whether an inverse-square pull can come out of counting:

| study | result |
|---|---|
| [foam](tools/foam/README.md) | one defect in a 3D foam does not make the medium around it denser as 1/r |
| [count-field](tools/count-field/README.md) | one source gives a 1/r field on average, but not for a fixed probe; [many independently turned sources](tools/count-field/LUMP.md) do give an even one |
| [two-atoms](tools/two-atoms/README.md) | a repeated step on one link pulls as 1/r², if a step takes the two distances in ticks; it fails for lumps |
| [three-atoms](tools/three-atoms/README.md) | with a link for each pair, the pulls of many atoms add while the atoms in view stay the same |
| [join-grid](tools/join-grid/README.md) | on a grid of joins one kind of twist forms closed lines and another is points; with a turn in every link lines can end, and only the ends count |
| [crystal](tools/crystal/README.md) | electrons that only hop on a hexagon grid: two halves, mass as a difference between them, a hidden half turn, and edges that conduct; and walls on a ring that carry halves or thirds of a charge, and empty ones hold together in threes once one pattern is cheaper; two kinds do not split, but a proton made of them does not last |
| [neutron](tools/neutron/README.md) | a neutron's decay as + and × in cott-ledger: what is missing, and which counts it needs |
| [quark-loop](tools/quark-loop/README.md) | every small graph of + and ×: the smallest that force a turn all force a third, and three more nodes join it to a quark's two halves |
| [grouping](tools/grouping/README.md) | counts of defects survive zooming out if coarse links carry the turns of the fine ones |

## Documentation

| page | what it covers |
|---|---|
| [The specification](docs/specification.md) | start here for `CottLean`: notation, main results, what is classical and what is new |
| [The pair and its readings](docs/readings.md) | the six readings and how they relate; logarithms and bases without π |
| [Zero, cancellation and roots](docs/zero.md) | zeros with a scale, what an exact cancellation leaves, and square roots |
| [The rings on one carrier](docs/rings.md) | every quadratic ring as one product on the pairs; where classical formulas collapse |
| [Angles and the mediant](docs/angles.md) | angles as rays, counting full turns, rational trigonometry, the mediant tree |
| [The tower](docs/tower.md) | why division needs pairs of pairs; ℚ(i) built two ways |
| [Laws, hardware and the literature](docs/laws.md) | registers, common meadows and fracpairs, the law atlas |
| [Not covered](docs/not-covered.md) | what `CottLean` does not prove yet, or states in prose only |
| [Files](docs/files.md) | every module of `CottLean` |
| [Roadmap](https://sibarum.github.io/research/roadmap.html) | which parts of physics are proved or run, what is missing, and what comes next |
| [What we assume](docs/assumptions.md) | every assumption behind the results, and whether it is open, settled, chosen or borrowed |
| [What we guess](docs/guesses.md) | what we would like to be true and have not shown, and what would sink it |
| [Experiments](docs/experiments.md) | what each experiment covers in detail, and how one is laid out |

Each experiment keeps its own longer pages in its `docs/` folder, linked from its README.

## Building

Lean and Mathlib `v4.33.0`, pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get
lake build
```

`lake exe cache get` downloads Mathlib's prebuilt files. Without it, the first build compiles Mathlib from source.
`lake build` builds everything; `lake build Distinctions` builds one library.

## Checking the axioms

```
lake env lean AxiomCheck.lean
```

After a build, this walks every declaration in every module of `CottLean` and of each experiment. It fails if any of them
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, so a `sorry` or a `native_decide`
fails it.

Nothing runs these checks automatically, so run them by hand before a release. If a change adds or renames a declaration
in `CottLean`, also regenerate `declarations.txt`, the list of names that cott-engine cites:

```
lake env lean scripts/Declarations.lean
```


## License

Code is under the [Apache License 2.0](LICENSE), and documentation and other text under
[CC BY 4.0](LICENSE-docs). See [NOTICE](NOTICE).
