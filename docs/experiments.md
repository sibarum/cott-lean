# Experiments

Part of the [cott-lean documentation](../README.md#documentation).

The repository holds more than one Lean library. `CottLean` is the specification that cott-engine cites.
Beside it, each **experiment** is a library of its own: a place to try a direction without being bound by
the specification's settled choices, and without changing what the engine cites.

| experiment | what it explores | README |
|---|---|---|
| `AlgebraicPhysics` | one algebra of unquotiented pairs for every kind of 2D motion, with a derivative layer; the electromagnetic charge side through the Eisenstein ℤ₆, with `3(B − L)` derived from anomaly cancellation and mass; the tessarine as a spinor, up to Weyl spinors, the Clifford relation and lattice gauge fields with doublers, Ginsparg–Wilson and the overlap index in a gauge field (exact in 2D and 4D); a baseline of known physics on qubits, quantum walks from the free Dirac walk to many fermions in 3 + 1D and the Thirring interaction, whose breathers match sine-Gordon's by Bethe ansatz; rung 1's step tested against the tessarines; walks with their sites in ℤ[ζ₁₂], planar and Galois-twisted; and the tessarines with a null pair as the conformal algebra Cl(4,1) | [`AlgebraicPhysics/README.md`](../AlgebraicPhysics/README.md); [the baseline](../AlgebraicPhysics/docs/baseline.md); [units and readings](../AlgebraicPhysics/docs/units-and-readings.md) |
| `CliffordMachine` | a stabilizer tableau for Clifford gates and measurement, proved as the specification for GPU kernels, with the kernels beside it: the row rules against their matrices, the invariants, measurement and its outcomes, `CZ` as an Ising coupling, the cost and depth bounds that make it Gottesman–Knill, its equality with the full state vector, the Walsh–Hadamard transform read off the tableau, the spectra of Hamiltonians with H₂ solved and H₄ certified, and the Kuramoto dynamics with its Ising energy; and a new direction, an entangled pair as one rotor, with the middle dropping out of the comparison and Bell, GHZ, W states, Hong–Ou–Mandel, the delayed-choice eraser and Aharonov–Bohm read as comparisons of records | [`CliffordMachine/README.md`](../CliffordMachine/README.md); [Memory: tableau vs. state vector](../CliffordMachine/docs/representation.md); [rotors and Bell correlations](../CliffordMachine/docs/rotors-and-bell.md) |
| `BellCorrelations` | no longer the working theory, which is now the rotor direction in `CliffordMachine`; the correlation of two entangled spins: what forces the cosine, what allows the violation, the singlet as a map carried along a path, paths that turn the halves, and how a record of one half weakens the violation with no threshold and gains exactly what the bond loses, and two bonds joined at a junction into one | [`BellCorrelations/README.md`](../BellCorrelations/README.md); [working note](../BellCorrelations/docs/bell-correlations.md) (history) |
| `FlatGravity` | gravity with space exactly flat, carried by slow clocks and boosts: where the second half of light bending comes from, why the two halves are equal, and the same turn round an orbit | [`FlatGravity/README.md`](../FlatGravity/README.md); [working note](../FlatGravity/docs/flat-gravity.md) |
| `OrientationAlgebras` | four-integer algebras that chart every orientation of 3D space without singularities, as alternatives to the quaternions: the twisted pairs `i² = a`, `j² = b`, `ij = −ji`, their turns `q·v·q̄` with the scale kept, why the definite members have no singular element and the split one does, and which turns each makes exact; the icosians over `ℤ[φ]`, whose 120 units of norm 1 are all of them and turn space as the icosahedron; and the classical charts, Rodrigues and Euler, as quotients that add the singularities (half turns, gimbal lock) the pairs do not have | [`OrientationAlgebras/README.md`](../OrientationAlgebras/README.md) |
| `Distinctions` | a graph of binary partitions with no values, where values and the names of the two operations belong to a perspective; the foundation, two sides that cancel under both operations with labels that depend on the reading, modelled by a currency trade; what it forces (the opening rules, numbers as rounds of `split`) and what it does not (`a * a = -1`, which needs the same values in both readings); and the natural numbers, integers and rationals built from graphs, with distributivity as the one thing added; and the smallest recipes that open pairs, listed in full, with what swapping `+` and `*` does to them; one relation, a pair and its two closings, whose uses reach exactly the naturals, integers, rationals and square roots; and graphs with a branch node, where distributivity is the rule linking `*` to `+`, and where one graph run with each operation gives the logarithm at every fraction | [`Distinctions/README.md`](../Distinctions/README.md) |
| `Ticks` | a distinction graph that settles instead of being solved: coordinates belong to a character and change only by its own ticks, with five constraints on order and alignment; planes and directions that are not given but emerge, a second plane where three places must be half a turn apart; lattices built as graphs, cubic, face-centred cubic and others, that fill with valid coordinates from one, on every walk tried, and true distance in the face-centred one, proved from its steps being equally long; order proved to settle from any values, and a loop that never rests; and how angles settle, measured | [`Ticks/README.md`](../Ticks/README.md) |

## How an experiment is laid out

* **A library.** A `[[lean_lib]]` entry in `lakefile.toml` named after the experiment, listed in
  `defaultTargets`, so `lake build` builds it and `lake build <Name>` builds it alone.
* **A root file and a folder.** `<Name>.lean` at the top level imports every module, and the modules live
  in `<Name>/`.
* **Its own namespace.** Declarations go in `namespace <Name>`, opening what they use (`open T`), never
  adding to `CottLean`'s namespaces.
* **One direction of import.** An experiment may import `CottLean`. `CottLean` never imports an
  experiment. A result that should become part of the specification is moved into `CottLean` on purpose,
  with its README entry.
* **Checked, not cited.** `AxiomCheck.lean` imports every experiment and checks it like `CottLean`
  (add a `#check_axioms_under <Name>` line). Experiments stay out of `declarations.txt`.
* **A README in its folder**, `<Name>/README.md`, with these sections:
  1. *Question*: what the experiment tries to find out, in a few sentences.
  2. *Status*: what is proved, what is open, and the date of the last change.
  3. *From CottLean*: what it imports, and **where it departs** from the specification's settled
     choices (a different zero, a different `ω`, a law it drops), so the departure is never silent.
  4. *Files*: a table, one row per module, as in [files.md](files.md).
  5. *Building*: `lake build <Name>`, and anything else it needs.
* **Longer writing in `<Name>/docs/`**: hypothesis documents, design notes and test plans. Each claim in
  them says whether it is established, derived, a hypothesis, or proved, naming the Lean file.
* **Listed here**, one row in the table above, and in the root README's table, there with only its question and state.
