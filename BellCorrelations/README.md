# BellCorrelations

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

**No longer the working theory (2026-12-20).** The rotor direction in `CliffordMachine`,
[Clifford machines: distinction, rotors and Bell correlations](../CliffordMachine/docs/rotors-and-bell.md), with its
proofs in `CliffordMachine/Rotors.lean`, replaces this experiment's interpretation and carries none of its assumptions
over. What is proved below stays proved, as standard quantum mechanics; the working note is kept as history.

**Two pages, kept apart.** This one says what is proved. The working note,
[Bell Correlations as Macro Entanglement](docs/bell-correlations.md), holds the interpretation: the *probability bond*,
how it maps onto standard terms, the experiments, the neighbouring interpretations and the questions still open.

## Question

Two entangled spins, measured far apart along directions `a` and `b`, agree or disagree with correlation `−cos(a − b)`.
No model in which each side answers from what it carries gives that curve. What forces the cosine, what allows the
violation, what do the paths of the two halves do to it, and how does it fade when one half is disturbed?

## Status

Last change 2026-12-17. Everything in this section is proved in `Bell.lean`. It is standard quantum mechanics for
spin-1/2, with settings in one plane, and favors no interpretation.

`S` is the CHSH combination of four correlations, `E(a, b) + E(a, b') + E(a', b) − E(a', b')`. Local models keep
`S² ≤ 4`, and quantum mechanics allows up to `S² = 8`.

### Where the cosine comes from

* **Linearity forces it.** A correlation that is linear in each setting direction, is `−1` at equal settings and is at
  most `1` in size is `−cos(a − b)` (`cosine_of_linear`). The straight line of the simplest local model is not linear in
  that sense (`line_not_linear`).
* **The singlet has it** (`singlet_corr`), and reaches `S = −2√2` at the usual four angles (`singlet_chsh`).
* **The bond is a map.** Carried from one side through the source to the other, a spin comes out flipped (`bond_flip`),
  and the correlation is half the trace of the closed path (`mean_path`). Each half alone is completely random
  (`half_left`, `half_right`).

### What allows the violation

* **Both sides must fail to commute.** `S² = 4 − [A, A'][B, B']` in any ring (`chsh_sq`), so `S² = 4` if either side's
  two observables commute (`chsh_sq_of_commute`).
* **The part the trace drops sets the size.** Two settings multiply to a scalar `cos(a − b)`, which the trace keeps, and
  a bivector of size `sin(a − b)`, which it drops and which is the part that does not commute (`spin_mul`, `spin_comm`).
  In the singlet the mean of `S²` is `4 − 4 sin(a − a') sin(b − b')`, at most `8` (`singlet_chsh_sq`,
  `singlet_chsh_sq_le`).
* **No-signaling does not pick out quantum mechanics.** A link that touches only how often two fair outcomes match never
  signals (`no_signal_left`, `no_signal_right`), and one such link reaches `S = 4` (`box_nonneg`, `box_chsh`).

### Along paths that turn the halves

If one half is turned by `g` on its way and the other by `h`, as gravity can do, the correlation is
`−cos(a − b − (g − h))` (`carried_corr`). Turning one setting by the difference gives the flat correlation back
(`carried_realign`), so the bond is intact. Neither side sees the turns alone (`carried_left`, `carried_right`); the
joint record does (`carried_flat_iff`).

### When one half leaves a record

* **No threshold.** If the surroundings carry off a record of one half along one direction, of fullness `D` from `0` to
  `1` (`sin t` in the proofs), the largest `S²` left is `8 − 4D²`, and it is reached (`recorded_chsh_le`,
  `recorded_chsh_reach`). The local bound can be broken until the record is complete (`recorded_no_threshold`).
* **What the bond loses, the record gains.** Run the same test between one half and the record instead of between the two
  halves, and the largest `S²` is `4D²` (`record_chsh_le`, `record_chsh_reach`, `budget_split`). The two shares never add
  up to more than `8`, whatever the settings (`budget_le`), and for a record of any fullness one pair of settings of the
  shared half gives exactly `8` (`budget_reach`). The record's share never passes the local `4`, so it breaks no local
  bound.
* **The record knows both halves equally well**, though it met only one (`record_corr_far`).
* **Noise in every direction at once does have one.** The violation is possible only while more than `1/√2` of the
  correlation is left (`noise_threshold`).

### Two bonds joined at a junction

Take two separate singlets, `1–2` and `3–4`, and measure the inner halves `2` and `3` together. The outer halves `1` and
`4` never meet. This is entanglement swapping.

* **The path runs through both sources and the junction.** The map from `1` to `4` is `bond · J · bond`, with `J` the
  junction's outcome (`swapped_eq`), and the correlation is the trace of the closed path over its value with nothing
  measured (`swapped_path`).
* **Every outcome leaves a bond at full strength.** The four outcomes are a complete measurement (`junction_perp`,
  `junction_complete`) and equally likely (`chance_eq`). They leave `−cos(a − b)`, `cos(a − b)`, `cos(a + b)` and
  `−cos(a + b)` (`swapped_corr`), and each reaches `S = −2√2` (`swapped_chsh`).
* **Told the outcome, one side can undo it.** Changing its setting gives the singlet's correlation back (`swapped_fix`).
* **Without the outcome there is nothing.** Averaged over the outcomes, every observable of the outer halves has the mean
  of a completely random pair (`swapped_unknown`), so their correlation is `0` (`swapped_unknown_corr`).

### What zero interval cannot do

Two detections, each at zero interval from the source, need not be at zero interval from each other (`back_to_back`),
and any two events share an event at zero interval from both (`null_bridge`). A transitive relation that holds across
every zero interval therefore holds between all events (`pinch_total`), so zero interval cannot be what links the two
sides.

### Proved elsewhere

* No local model gives the cosine: `no_local_cosine` in [`CliffordMachine/Kuramoto.lean`](../CliffordMachine/Kuramoto.lean).
* The bound `2√2` for every quantum state: Mathlib's `tsirelson_inequality`.

### Limits and open

* The turns `g` and `h` are given, in the plane of the settings. **Open:** getting them from a metric, and turns out of
  that plane.
* The record is along one direction, with the settings in a plane through it. **Open:** settings out of that plane.
* The junction measures its two halves completely. **Open:** a weak or noisy junction, and chains of more than two bonds.
* The budget of `8` is proved for the singlet with such a record. **Open:** the same limit for every state of three
  spins (Toner and Verstraete 2006).
* Polarization, where the angles double, is described in the note but not formalized.
* Whether the other outcomes also occur is a question of interpretation, left open in the note.

## From CottLean

**Imports:** nothing. `Bell.lean` uses only Mathlib: real matrices, trigonometry and the Kronecker product.

**Where it departs:** nowhere. It uses none of the specification's pairs or choices, so it neither follows nor changes
them.

## Files

| file | contents |
|---|---|
| `Bell.lean` | `cosine_of_linear`, `line_not_linear`; `chsh_sq`, `chsh_sq_of_commute`; `joint`, `no_signal_right`, `no_signal_left`, `box_nonneg`, `box_chsh`; the singlet, `singlet_corr`, `singlet_joint`, `singlet_chsh`; `bond`, `bond_flip`, `mean_path`, `half_left`, `half_right`; `turn`, `turn_sq`, `spin_mul`, `spin_comm`, `singlet_chsh_sq`, `singlet_chsh_sq_le`; `carry`, `carry_spin`, `carry_add`, `carry_path`, `carried`, `carried_eq`, `carried_same`, `carried_len`, `carried_corr`, `carried_realign`, `carried_left`, `carried_right`, `carried_flat_iff`; `mark`, `mark_le`, `mark_reach`, `recorded`, `recordedMean`, `recorded_len`, `recorded_corr`, `recordedS`, `recorded_chsh_le`, `recorded_chsh_reach`, `recorded_no_threshold`, `noise_threshold`; `recordMean`, `recordMeanFar`, `record_corr`, `record_corr_far`, `recordS`, `record_chsh_le`, `record_chsh_reach`, `budget_le`, `budget_reach`, `budget_split`; `chain`, `chain_len`, `junction`, `junction_perp`, `junction_complete`, `swapped`, `swappedMean`, `chance`, `swapped_eq`, `swapped_path`, `swapped_len`, `chance_eq`, `swapped_corr`, `fix`, `swapped_fix`, `swapped_chsh`, `swapped_unknown`, `swapped_unknown_corr`; `back_to_back`, `null_bridge`, `pinch_total` |
| `docs/bell-correlations.md` | a working note, interpretation rather than results: Bell correlations as a probability bond, a property of the whole setup, mapped onto standard terms, with the experiments, the neighbouring interpretations and the open questions |

## Building

```
lake build BellCorrelations
```

`lake build` builds it too, as a default target. `lake env lean AxiomCheck.lean` checks its axioms.
