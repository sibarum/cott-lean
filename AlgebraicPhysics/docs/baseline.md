# The baseline: known physics on qubits, as exactly as it can be run

Part of the [`AlgebraicPhysics`](../README.md) experiment. Started 2026-12-18. Claims are marked **established**
(known physics, cited), **proved** (Lean, file named), **measured** (a run of a tool, with its size and duration), or
**hypothesis**.

## Why

The particle sketch tried to guess new dynamics before there was a feel for the physics it had to reproduce. Each
hand-written rule was checked against known physics only after it was written, and each check opened the next gap
([the reframe](units-and-readings.md) says how). The baseline turns that around.

> Starting from the [Clifford machine](../../CliffordMachine/docs/machine.md)'s qubits, build the most accurate
> simulator of reality that known physics allows. Get the mathematics aligned at that level first. Only then ask
> what the algebra of this project forces.

The baseline is **not** a new theory. It is the established one, written so that every piece can be compared with
this project's structures term by term: what is a translation, what is a ring unit, what is a scaled unitary, what is
Clifford, what is magic, and what is put in by hand.

## What the baseline is

Known physics already answers "the most accurate simulator on qubits": **lattice quantum field theory on qubits**
(established: Kogut and Susskind 1975 for the Hamiltonian lattice; Jordan, Lee and Preskill 2012 for quantum
algorithms for field theory). This project uses its **quantum cellular automaton** form: a tick is an exact unitary
built from local gates, with no Trotter error and a strict light cone (established: Bialynicki-Birula 1994;
Meyer 1996; Bisio, D'Ariano and Tosini 2015; Arrighi, Bény and Farrelly 2020 for one-dimensional QED). That is the
same shape as [the reframe](units-and-readings.md)'s step: lattice translations and scaled unitaries per site, nothing
else.

Each rung is worked the same way.

1. **Lean** states the rung's walk exactly, over ℤ[i] or ℤ[ζ₁₂], with the scale deferred, and proves its kinematics:
   unitarity, light cone, dispersion, symmetries.
2. **An exact run** in integers checks those statements on concrete fields.
3. **A comparison at the same scale**: the walk against the reference model (the continuum equation, or exact
   diagonalization of the lattice Hamiltonian) with the same number of sites, the same duration and the same initial
   state. Reports carry their size and duration. Deviations are measurements, not verdicts.
4. **A cost ledger**: which parts of one tick are Clifford (a tableau runs them exactly), which are free-fermion
   (matchgates, classically cheap at any angle: established, Valiant 2002; Terhal and DiVincenzo 2002), and which are
   magic. Physics that is neither is where a quantum simulator does work a classical one cannot, and where this
   project's algebra has to earn its keep.

## The ladder

| rung | content | reference checks | status |
|---|---|---|---|
| 0 | free Dirac walk, 1 + 1D, one particle | dispersion `cos ω = cos μ · cos k`, light cone, continuum Dirac at small `k` and `μ` | **done**, below |
| 1 | many fermions; the Dirac/Weyl walk in 3 + 1D | fermion encodings beyond 1D (Jordan–Wigner is nonlocal there; Bravyi–Kitaev 2002, Verstraete–Cirac 2005), isotropy, doublers | **done**, below: many fermions in 1 + 1D and 3 + 1D, and the Thirring walk as a first interaction, its two-particle bound states converging to the continuum, and the filled sea's whole breather tower matching sine-Gordon by Bethe ansatz |
| 2 | U(1) gauge field in 1 + 1D: the Schwinger model | pair production, string breaking, chiral condensate; exact diagonalization at small `N` (run on trapped ions: Martinez et al. 2016) | |
| 3 | QED as a walk in 3 + 1D | Coulomb's law, emission, tree-level scattering | |
| 4 | non-abelian SU(2), SU(3), with truncated links | confinement in small volumes | |

**Paused at rung 1** (2026-12-19). Rungs 3 and 4 are open research problems rather than consolidation, and rung 1
already gives a correct step with mass, a light cone, exclusion, a binding interaction and the right vacuum. So the
next work tests the project's algebra against that step: [units-and-readings.md](units-and-readings.md), "Rung 1's
step, entered". Rung 2 waits until that test asks for a gauge field.

What this gives the rest of the project: the particle sketch's rules (the mirror, emission, occupancy) stop being
guesses checked one at a time. Each is compared with what the standard walk does at the same scale, and the reframe's
question, which readings the step descends to, is asked of a step already known to be right.

## Rung 0: the Dirac walk in 1 + 1D

[`DiracWalk.lean`](../DiracWalk.lean); the runs are [`tools/DiracWalkBench.java`](../../tools/DiracWalkBench.java).

**The walk.** A field on a ring of `N` sites has a left-mover and a right-mover at each site. One tick applies the coin
`C = [n, i·m; i·m, n]` at every site, then moves the left-mover one site left and the right-mover one site right. The
coin is a scaled unitary over ℤ[i], `C·C† = (n² + m²)·1` (`massCoin_unitary`), and its angle is the mass,
`μ = atan(m/n)`. This is the established one-dimensional Dirac walk; nothing in it was chosen for this project except
keeping the scale as a pair.

### Proved

| statement | Lean |
|---|---|
| After `t` ticks the value at `x` depends only on the field within `t` sites: nothing outruns light, for any coin over any commutative ring | `step_local`, `light_cone` |
| The massless walk (`C = 1`) moves exactly one site per tick | `massless` |
| One tick multiplies `Σ|ψ|²` by exactly `n² + m²`: probability is kept, the scale deferred | `coin_norm`, `total_step` |
| A plane wave stays a plane wave, carried by `T(z) = diag(z, z⁻¹)·C` | `plane_wave` |
| `T² = n(z + z⁻¹)·T − (n² + m²)`, so every eigenvalue satisfies `λ² − n(z + z⁻¹)λ + (n² + m²) = 0` | `transfer_char`, `dispersion` |
| A field times an alternating sign evolves as the field times `−1` per tick: the mode at `k = π` is the mode at `k = 0` with `λ ↦ −λ` | `staggered` |
| The coin commutes with `X` and takes `Z` to `(n² − m²)·Z + 2nm·Y`, a multiple of one Pauli exactly when `nm = 0` or `n² = m²` | `massCoin_conj_X`, `massCoin_conj_Z`, `massCoin_clifford` |

Read with `z = e^{ik}` and `λ = √(n² + m²)·e^{iω}`, the dispersion is `cos ω = cos μ · cos k` (established: the
Dirac-walk dispersion), which near `k = μ = 0` is `ω² ≈ k² + μ²`, the relativistic `E² = p² + m²` in lattice units.
That reading of the angle is the one step taken outside Lean, as Born's rule is in the Clifford machine.

### Measured

`java tools/DiracWalkBench.java` (defaults `N = 512`, 200 ticks).

**Exact part**, 64 sites, 30 ticks, over ℤ[i]: for the coins `(n, m) = (1, 0), (1, 1), (3, 4), (5, 1)` the total
after every tick is exactly `(n² + m²)ᵗ` times the initial total, and the field is zero outside the light cone.

**Against the continuum**: a Gaussian packet in the right-mover, run through the walk and through the continuum Dirac
evolution `exp(i·t·(k·σz + μ·σx))` on the same 512 Fourier modes, for 200 ticks. Overlap `|⟨walk|Dirac⟩|²`:

| `(n, m)` | `μ` | width 4, `k₀ = 0` | width 4, `k₀ = 0.3` | width 16, `k₀ = 0` | width 16, `k₀ = 0.3` |
|---|---|---|---|---|---|
| (1, 0) | 0 | 1.000000 | 1.000000 | 1.000000 | 1.000000 |
| (20, 1) | 0.050 | 0.999113 | 0.998923 | 0.999713 | 0.998968 |
| (5, 1) | 0.197 | 0.983482 | 0.954102 | 0.999500 | 0.978669 |
| (2, 1) | 0.464 | 0.873668 | 0.196832 | 0.998671 | 0.387198 |
| (1, 1) | 0.785 | 0.677685 | 0.005916 | 0.997734 | 0.386553 |

The walk is the Dirac equation where `k` and `μ` are small against the lattice, and leaves it as either grows, as the
dispersion says it must.

### What rung 0 says

* **The kinematics are free.** Light speed, the light cone, exact probability and the relativistic dispersion all
  come from a translation and one scaled unitary per site. Nothing about motion was written by hand. This is the shape
  the reframe asked for, here in the established case.
* **Every mass that looks like Dirac is magic, for the one-particle coin.** The Clifford masses are `μ = 0`, `π/4`,
  `π/2` (`massCoin_clifford`). `π/2` does not move at all (`cos ω = 0`), and `π/4` is a lattice-scale mass whose packets
  leave the continuum within 200 ticks (overlap 0.006 for a moving narrow packet). So a mass small against the lattice
  is past the `T` boundary, exactly where §3d of the particle sketch found the internal clock (`tick5_not_clifford`).
  This holds within the coin form `[n, i·m; i·m, n]` with integer `n`, `m`.
* **A small mass costs scale.** `μ ≈ m/n`, so a mass `μ` needs a coin of scale about `1/μ²`. With the scale deferred
  this costs nothing in exactness, but the integers grow by `log(n² + m²)` digits per tick (the exact run's totals
  reach 44 digits in 30 ticks at scale 25). How the ring ℤ[ζ₁₂] changes this, with more units than ℤ[i], is open.
* **The mode at `k = π` is the mode at `k = 0` with a sign per tick** (`staggered`). Compare `Doublers.lean`, where
  the naive lattice Dirac operator has a second species at `k = π` of opposite chirality. Whether the walk's `k = π`
  mode counts as a doubler depends on reading the tick's phase modulo `π`, so that question is left for rung 1, where
  chirality and many particles enter.

**Many particles** are rung 1. There the same coin is a two-qubit gate, and it is magic at every mass but
`μ = π/2` (`FermionWalk.fock_not_clifford`), so the one-particle and many-particle readings sort the masses
differently.

## Rung 1: many fermions

Done: steps 1 to 4 below, with the open items listed under Next. For 1 + 1D see
[`FermionWalk.lean`](../FermionWalk.lean); the runs are [`tools/FermionWalkBench.java`](../../tools/FermionWalkBench.java).

**The encoding.** One qubit per fermion mode, in Jordan–Wigner order: mode `2x + a` is site `x`, component `a`. A
site's two modes are adjacent, so the coin needs no Jordan–Wigner string. It acts as `fock C`: `1` on the empty site,
`C` on one particle, `det C` on two, because `(C c₀†)(C c₁†) = det C · c₀† c₁†` for anticommuting `c†`
(established: the exterior power). The shift is a permutation of modes, run as a network of fermionic swaps.

### Proved

| statement | Lean |
|---|---|
| Second quantization is a homomorphism: `fock (C·D) = fock C · fock D`, `fock 1 = 1` | `fock_mul`, `fock_one` |
| `fock C` keeps particle number | `fock_conserves` |
| Every coin is a matchgate: the blocks `{00, 11}` and `{10, 01}` have the same determinant, `det C` | `fock_matchgate` |
| The scale is per particle: `fock W·(fock W)† = diag(1, s, s, s²)` | `fock_massCoin_scale` |
| The fermionic swap is the second quantization of the one-particle swap, `fock X = fSWAP` | `fswap_eq` |
| At `μ = π/2` the coin is `iSWAP` | `iswap_eq` |
| If `n·m ≠ 0`, `fock W` takes `Z ⊗ 1` to no multiple of a Pauli string: every massive coin but `μ = π/2` is magic on qubits, `√iSWAP` (`μ = π/4`) included | `pauli_pattern`, `fock_conj_entries`, `fock_not_clifford` |
| Two fermions: the walk acts on each slot of an antisymmetric field, and keeps it antisymmetric | `step_apply`, `step2_apply`, `step2_antisymm` |
| Slater determinants stay Slater determinants: `u ∧ v` goes to `step u ∧ step v` | `step2_wedge` |
| One tick multiplies the two-particle total by exactly `(n² + m²)²` | `total_eq`, `total2_swap`, `total2_step2` |

### Measured

`java tools/FermionWalkBench.java` (4 sites, 8 qubits, 6 ticks) and `java tools/FermionWalkBench.java 5 4` (5 sites,
10 qubits, 4 ticks), exact over ℤ[i], for the coins `(n, m) = (1, 0), (0, 1), (1, 1), (2, 1), (3, 4)`. A random
state over all sectors with at most three particles runs through the qubit circuit. After every tick, for every
occupied set `S` of up to three modes, its amplitude equals `Σ_T det(U[S, T])·ψ(T)`, the `k × k` minors of the
one-particle walk `U` (`DiracWalk.step`) run for the same ticks. The total of the `k`-particle sector is multiplied by
exactly `(n² + m²)ᵏ` per tick, and no sector above 3 is ever reached. A copy of the tool whose fermionic swap drops its
sign fails the minors check at `(1, 1)`, so the check is sensitive to the fermionic signs.

So the qubit circuit's `k`-particle sector is the `k`-th exterior power of rung 0's walk. That is measured, not
proved: Lean has the two-mode gate and the two-fermion walk, but not the circuit on `2N` qubits.

**The ledger per tick**, 1 + 1D: `N` coin gates, Clifford at `μ ∈ {0, π/2}` and magic otherwise; 16 fermionic swaps
at `N = 4` and 22 at `N = 5` for the shift, all Clifford. The wrap-around mover crosses the whole chain, which is the
cost of the Jordan–Wigner order on a ring. Every gate is a matchgate, so the free walk is classically cheap at every
mass however much magic it holds (established: Valiant; Terhal and DiVincenzo; Jozsa and Miyake 2008). Magic alone
does not measure what a quantum simulator does that a classical one cannot. Interactions do, which is step 4.

### The walk in 3 + 1D

[`WeylWalk.lean`](../WeylWalk.lean); the runs are [`tools/WeylWalkBench.java`](../../tools/WeylWalkBench.java).

**The walk.** Rung 0 moved each spinor component along the one axis. In three dimensions the spinor is split along a
different Pauli matrix for each axis: along axis `j` the `σ_j = +1` part moves one way and the `σ_j = −1` part the
other, `(A_j ψ)(r) = (1 + σ_j)ψ(r + e_j) + (1 − σ_j)ψ(r − e_j)`, a scaled unitary of scale 4. One tick of the **Weyl
walk** is `W = A_x A_y A_z`, of scale 64, a power of 2. Each coordinate moves by exactly one site per tick, so a tick
reaches the eight neighbours `(±1, ±1, ±1)`. Those generate the body-centred cubic (BCC) lattice, the lattice of the
Weyl automata of Bisio and collaborators (established: arXiv:1601.04832). Their dispersion is
`ω = arccos(c_x c_y c_z ∓ s_x s_y s_z)`; this walk has the same one with the sign `+` (`weyl_dispersion`), so it is
at least isospectral with one of theirs. Whether it is the same automaton up to a change of basis is not checked.
The **Dirac walk** runs the left-handed spinor by `W` and the right-handed one by `W'` (the projectors exchanged),
then mixes them at every site with rung 0's mass coin. It is built from translations and scaled unitaries only.

| statement | Lean |
|---|---|
| After `t` ticks the value at `r` depends only on the field within `t` sites along every axis | `box_step`, `box_ax`, `box_weyl`, `light_cone` |
| Each axis multiplies `Σ|ψ|²` by exactly 4, a Weyl tick by 64, either handedness | `norm_split`, `norm_proj`, `total_ax`, `total_axR`, `total_weyl`, `total_weylR` |
| A plane wave stays one, carried by `T_j = (z + w) + (z − w)σ_j` and `W = T_x T_y T_z` | `ax_plane_wave`, `weyl_plane_wave`, `axR_plane_wave`, `weylR_plane_wave` |
| `det W = 64` and `tr W = 2(c_x c_y c_z + i·s_x s_y s_z)`, `c = z + w`, `s = z − w`, so `λ² − tr W·λ + 64 = 0` | `weyl_det`, `weyl_trace`, `cayley2`, `eigen2`, `weyl_dispersion` |
| `W·W' = 64`: at each momentum the right-handed walk is the left-handed one run backwards | `tr1_mul_tr1R`, `weyl_mul_weylR` |
| The Dirac walk multiplies the total by exactly `64(n² + m²)` | `total_dirac` |
| On a momentum with `W v = λv`, `W' v = λ'v`, the Dirac walk acts on the chiralities as `[nλ, imλ'; imλ, nλ']`, so `μ² − n(λ + λ')μ + (n² + m²)λλ' = 0` | `dirac_plane_wave`, `dirac_dispersion` |

With `z = e^{ik}` and `λ = 8e^{iω}`, the Weyl dispersion reads `cos ω = cos k_x cos k_y cos k_z +
sin k_x sin k_y sin k_z`. Near `k = 0` it is `ω² ≈ |k|² − 2·k_x k_y k_z`: massless and isotropic at second
order, with a first anisotropy that is odd under `k ↦ −k`. With `λλ' = 64` the Dirac dispersion reads
`cos ω = (n/√s)·cos ω_W`, rung 0's relation with the Weyl walk's `ω_W` in place of `k`.

**Measured.** `java tools/WeylWalkBench.java` (defaults: 48³ sites, 16 ticks, packet width 6).

* Exact, over ℤ[i], 10³ sites, from one site: the total is exactly `64ᵗ` times the start for 4 ticks, the field stays
  within `t` sites on every axis, and every coordinate has moved by `t` mod 2, so the walk stays on one BCC lattice.
  The Dirac walk's total is exactly `(64(n² + m²))ᵗ` times the start for 3 ticks at `(n, m) = (1, 0), (1, 1), (3, 4)`.
* The dispersion against the continuum `ω = |k|`. Along an axis it is exact, `ω = |k|` (`c_y = c_z = 1`,
  `s_y = s_z = 0`). Along `(1, 1, 0)` the walk is slower by 0.04% at `|k| = 0.1` and 1.6% at `0.6`, the same for
  `±k`. Along `(1, 1, 1)` it differs by `−2.0%` and `+1.9%` at `|k| = 0.1` for the two senses, and by `−14.5%` and
  `+9.2%` at `0.6`: the parity-odd term, of relative order `|k|`.
* A packet against `exp(i·t·k·σ)` on the same 48³ modes, 16 ticks, width 6. Overlap `|⟨walk|continuum⟩|²`:

  | `|k₀|` | `(1,0,0)` | `(1,1,0)` | `(1,1,1)`, `+` | `(1,1,1)`, `−` |
  |---|---|---|---|---|
  | 0.3 | 0.986 | 0.959 | 0.944 | 0.967 |
  | 0.6 | 0.981 | 0.817 | 0.734 | 0.893 |

  Along `(1, 1, 1)` at `|k₀| = 0.6` the two senses travel 9.4 and 15.8 sites where the continuum's travel 14.8 and 14.5.
  A narrower packet, width 3 on 48³, gives lower overlaps (0.84 along an axis at `|k₀| = 0.3`), as its momentum
  spread reaches the anisotropic region. That the overlap climbs to 0.98 as the packet widens is the sign that the
  two evolutions agree where they should.

**What the 3 + 1D walk says.**

* **Light, probability and the relativistic dispersion are again free**: three one-axis steps, each a translation and
  a projector pair, and nothing else.
* **The one-particle walk is Clifford-friendly**: its scale is 64, a power of 2, and each axis is a basis change into
  `σ_j`'s eigenbasis, a spin-controlled shift, and back. The mass coin is magic as in rung 0.
* **Isotropy is not exact**: the walk is the continuum only to second order, and the first error is parity-odd and
  largest along the body diagonals. That is the cubic (BCC) lattice showing. The ℤ[ζ₁₂] lattice of
  `Lattice12.lean` has 12-fold rotations instead, and whether a walk on it is isotropic to a higher order is a
  question this rung now makes concrete.
* **The cubic lattice holds four copies of the walk.** Each tick moves every coordinate's parity, so the eight
  parity classes pair into four BCC lattices that never meet. Read on one of them, momenta that differ by
  `(π, π, 0)` and its permutations are the same mode, which is why the other zeros of `cos ω = 1` at those momenta are
  not doublers of the BCC walk.

### Many fermions in 3 + 1D

[`FermionWeyl.lean`](../FermionWeyl.lean); the runs are [`tools/FermionWeylBench.java`](../../tools/FermionWeylBench.java).

**The circuit.** One qubit per mode, in Jordan–Wigner order: site `(x, y, z)`, spin fastest, then `x`, `y`, `z`. Each
axis of the walk factors exactly into a basis change, a shift and the change back (`ax_factor_x`, `ax_factor_y`):
`A_j ψ(r) = V_j†·((V_j ψ(r + e_j))₀, (V_j ψ(r − e_j))₁)`, with `V_x = [1, 1; 1, −1]` and `V_y = [1, −i; 1, i]`, each of
scale 2. Along `z` there is no basis change, `A_z ψ(r) = 2·(ψ(r + e_z)₀, ψ(r − e_z)₁)` (`ax_factor_z`). On qubits the
basis change is the two-qubit gate `fock V_j` on a site's two spin modes, and the shift is a permutation of modes, run
as a network of fermionic swaps.

| statement | Lean |
|---|---|
| Each axis is a basis change, a shift and the change back; `z` is a shift alone | `vX_unitary`, `vY_unitary`, `ax_factor_x`, `ax_factor_y`, `ax_factor_z` |
| Any two-mode gate `fock C` with `C·Z·C†` off the diagonal is magic on qubits | `fock_conj_ZI`, `fock_magic` |
| The basis changes into `σ_x`'s and `σ_y`'s eigenbases are magic on qubits | `vX_magic`, `vY_magic` |

**Derived: the many-fermion walk is magic in any encoding where Majorana operators are Pauli strings**, whatever the
factoring. That covers Jordan–Wigner, Bravyi–Kitaev, and the encodings with auxiliary fermions, whose Majoranas are
products of Pauli strings. A number-conserving free unitary with one-particle matrix `u` sends each Majorana operator to
a real combination of Majoranas, one term for each nonzero entry in its column of `u`'s real form. Distinct Majoranas
are distinct Pauli strings, which are linearly independent, so a Clifford gate needs one nonzero per column: `u` must
be a permutation with phases `±1, ±i`. A column of the walk's tick has entries at the eight neighbours
`(±1, ±1, ±1)`, so the tick is not Clifford in any such encoding. This is not in Lean: it needs the Fock space on
`2N` modes. It is also no cost for a classical simulator, since every gate is still a matchgate.

**Measured**, exact over ℤ[i]. A random state over all sectors with at most three particles runs through the circuit:
3 × 2 × 1 sites (12 qubits) and 2 × 2 × 2 (16 qubits) for 3 ticks, 3 × 3 × 1 (18 qubits) for 2. After every tick
every amplitude of up to three particles equals the `k × k` minor of the one-particle walk, built straight from
`A_j ψ(r) = (1 + σ_j)ψ(r + e_j) + (1 − σ_j)ψ(r − e_j)`, and each sector's total is multiplied by exactly `64ᵏ`. A copy
of the tool whose fermionic swap drops its sign fails on all three lattices. So the circuit is the walk's exterior
power in 3 + 1D too, Jordan–Wigner strings included.

**The cost of Jordan–Wigner.** Per tick, the circuit has `4·L³` basis-change gates (two per site for each of `x` and
`y`), all magic, and the fermionic swaps of the three shifts, all Clifford. The swaps are counted as the inversions
of each shift's permutation, the fewest adjacent swaps that do it in this order:

| `L` | modes | `x` | `y` | `z` | per mode `(x, y, z)` |
|---|---|---|---|---|---|
| 4 | 128 | 256 | 1,024 | 4,096 | 2.0, 8.0, 32.0 |
| 8 | 1,024 | 2,560 | 20,480 | 163,840 | 2.5, 20.0, 160.0 |
| 12 | 3,456 | 9,216 | 110,592 | 1,327,104 | 2.7, 32.0, 384.0 |
| 16 | 8,192 | 22,528 | 360,448 | 5,767,168 | 2.8, 44.0, 704.0 |

Per mode the `x` shift costs a constant, `y` grows like `L` (`3L − 4`) and `z` like `L²` (`2.75·L²` at `L = 16`). The
local walk, eight neighbours per site, costs about `L⁵` adjacent gates per tick in this encoding instead of `L³`. That
is Jordan–Wigner's nonlocality, measured. Encodings with auxiliary fermions make each hop a bounded number of local
gates at the price of more qubits (established: Verstraete and Cirac 2005; Bravyi and Kitaev 2002).

### A first interaction: the Thirring walk

[`ThirringWalk.lean`](../ThirringWalk.lean); the runs are
[`tools/ThirringWalkBench.java`](../../tools/ThirringWalkBench.java).

**The interaction.** The simplest that leaves the matchgate class is the Thirring model's on-site one,
`exp(iχ n₀ n₁)`: a phase when a site holds a particle in both modes. On qubits it is a controlled phase on a site's two
adjacent qubits, so it needs no Jordan–Wigner string. Its two-particle sector is solved exactly by Bisio, D'Ariano,
Perinotti and Tosini (arXiv:1711.03920; arXiv:1804.08508), which makes it a reference. As in their automaton, the
meeting sits between the two half-shifts. One tick is the coin, mode 0's shift, the meeting, then mode 1's shift.
Without the meeting the two half-shifts make rung 0's shift, so the free walk is unchanged.

Over `ℤ[i]` the phase is deferred like the coin's scale. For `z = a + ib`, the gate is `z̄` on a site with fewer than
two particles and `z` on a full one. It is a scaled unitary of scale `|z|²`, and its relative phase is
`z / z̄ = e^{iχ}`, so `χ = 2·arg z`.

| statement | Lean |
|---|---|
| the gate is a scaled unitary, `T·T† = |z|²` | `thirring_scale` |
| it commutes with every coin `fock C` on its site | `thirring_comm_fock` |
| the matchgate identity fails by `z̄·(z − z̄)`, so the gate is a matchgate only at `χ = 0` | `thirring_matchgate`, `thirring_matchgate_iff` |
| when `a·b ≠ 0` it takes `X ⊗ 1` to no multiple of a Pauli string: magic unless `χ ∈ {0, π}` | `thirring_not_clifford` |
| without the meeting, the two-particle tick is rung 1's free tick | `tick2_free` |
| a two-fermion field stays antisymmetric | `tick2_antisymm` |
| the two-particle total is multiplied by exactly `|z|²·(n² + m²)²` per tick | `total2_tick2` |
| moving both particles together commutes with the tick, so total momentum is kept | `tick2_translate` |

At `χ = π` the gate is `CZ` up to a phase: Clifford, but not a matchgate. Every other angle except 0 is outside both
classes. With the magic coin of rung 0, the circuit is then outside both classically simulable families at once.

**Measured, exactly.** On 8 and 10 qubits for 4 and 3 ticks, five pairs of coin and `z`, sectors up to three
particles:

* The qubit circuit agrees with the same tick built from one-particle matrices: each stage's minors, with the meeting
  as `z^p z̄^(N−p)` for `p` doubly occupied sites.
* The two-particle sector equals `tick2` run directly, times `z̄^(N−1)`.
* Each sector's total is multiplied by exactly `s^k |z|^(2N)` per tick.
* Without the fermionic swap's sign, the circuit disagrees with both.

Per tick the circuit has `N` coin gates, `N` meeting gates and the fermionic swaps of two half-shifts: 18 at `N = 4`
and 24 at `N = 5`, against 16 and 22 for rung 0's single shift.

**Bound states, against Bisio et al.** Bisio et al. find exactly one bound state of two particles at every total
momentum, for every coupling. They also find a "molecule" localized on one site when `e^{iχ} = e^{±2ip}`, with `p`
their half total momentum. The bench finds bound states from a secular equation, which is derived here and is not
from their paper. Conjugated by mode 1's shift, the tick is `V·W`, with `W` free and `V = 1 + (e^{iχ} − 1)·P`, where
`P` projects onto the pair on one site. At total momentum `K`, `e^{−iω}` is an eigenvalue on the antisymmetric pair
`φ`'s cyclic space exactly when

    Σ_e |⟨e|φ⟩|² · cot((ω − θ_e)/2) = −cot(χ/2),

summed over the free two-particle eigenvalues `e^{−iθ_e}` at `K`. Within a gap the left side decreases, so a gap holds
at most one root. A root in a gap of the free continuum is a bound state. The gap edges are found as the bands'
exact extrema, and the sum runs over 4000 momenta. Each state found is then built in real space on a ring of 192
sites and run through the walk's own tick.

* At `μ = 0.3` and `0.8`, `χ ∈ {0.05, 0.5, π/2, 2.5, −1}` and `K ∈ {0, 0.4, 1.0, 1.6, 2.4, 3.0}`, every one of the
  60 cases has two gaps and exactly one bound state.
* Every state is an eigenvector of the real-space tick to a residual of at most `5.6·10⁻¹⁴`.
* Weak coupling still binds. At `μ = 0.3`, `χ = 0.05`, the rms distance between the particles grows
  from 2.4 sites at `K = 0`, the continuum's 2.36 (below), to 49 at `K = 3`, far from the continuum.
* At `K = 0` the state stays close, because the `(+, −)` band is flat there. That flat band is the free walk's own
  degenerate eigenvalue `1`, which Bisio et al. describe as bound states at zero coupling. Those were not checked
  here.
* **The molecule.** At `χ = ∓K` the bound state sits at `ω = ±K`, to `10⁻¹⁵`, with weight `10⁻²⁷` beyond one site.
  This holds at both masses and at three momenta. In our convention, where `K` is the whole total momentum, this is
  their `e^{iχ} = e^{±2ip}`.
* Both signs of `χ` bind, one in each gap: `χ < 0` above the `(+, −)` band, `χ > 0` below it. This is **not** a
  disagreement with the continuum, as an earlier draft said. Coleman's result that only one sign of the coupling
  binds (the breathers, Coleman 1975) is about the theory with a filled Dirac sea. The walk's two-particle sector
  sits on the empty state, and its continuum is the two-body problem below, which binds at both signs too.

**Against the continuum, on the empty state.** The continuum the walk should approach is two Dirac particles of
mass `m` on the line, `H = Σ (v_a·(−i∂) + m σ_x)` with mode 0 moving left and mode 1 right, whose two moving
components take the phase `e^{iχ}` when they cross. That is the meeting read at the lattice scale: in relative
coordinates only the components `(0, 1)` and `(1, 0)` move, at speed 2, and the walk gives them `z/z̄ = e^{iχ}` each
time they meet. Solved by hand, at total momentum 0 with `x = x₁ − x₂`:

* `f₀₀ = f₁₁ = m·S/E`, with `S = f₀₁ + f₁₀` and `D = f₀₁ − f₁₀`; then `E·D = 2i·S'` and
  `S'' = −((E² − 4m²)/4)·S`.
* Antisymmetry, `f_ab(x) = −f_ba(−x)`, makes `S` odd and `D` even, so a bound state is `S = sgn(x)·e^{−κ|x|}` with
  `κ = √(4m² − E²)/2`.
* The crossing phase `f₀₁(0⁻) = e^{iχ} f₀₁(0⁺)` becomes `(1 + it)/(1 − it) = −e^{iχ}` with `t = 2κ/E`.
* So there is exactly one bound state, at `E = −sgn(χ)·M` with `M = 2m·|sin(χ/2)|`, decaying as `e^{−κ|x|}` with
  `κ = m·cos(χ/2)`. At total momentum `K`, Lorentz invariance gives `E = −sgn(χ)·√(M² + K²)`.
* At `χ → 0` the state does not come loose. It shrinks to contact at `E = 0`, the flat `(+, −)` band. At `χ → ±π` it
  comes loose at the edge `±2m`.

The coupling needs no matching. The crossing phase is `χ` on both sides, with no renormalization at this order.
The lattice mass is `m = μ` and the speed of light is 1, from `cos ω = cos μ·cos k`.

The run (Part 3 of the bench) takes `μ ∈ {0.2, 0.1, 0.05, 0.025}`, `χ ∈ {±0.5, ±π/2, ±2.5}` and `K = κ·μ` with
`κ ∈ {0, 1, 3}`, on rings of 4000 sites. It compares the quasi-energy and the rms distance at `K = 0`:

* Every case has exactly one bound state, on the predicted side.
* The relative error in `ω` falls by a factor of 4 each time `μ` halves, so it is second order. At `μ = 0.025` it is
  `1·10⁻⁵` to `3·10⁻⁴`, largest at weak coupling and high `κ`.
* The two signs of `χ` give mirror images, `ω(−χ) = −ω(χ)`, to every printed digit.
* The rms distance matches `1/(√2·m·cos(χ/2))`. At `μ = 0.025` it is 29.19 against 29.19 at `χ = 0.5`, 40.00
  against 40.00 at `π/2`, and 89.68 against 89.70 at 2.5.

So the walk's two-particle sector converges to its continuum, at second order, with `χ` taken over unchanged.

### The filled sea: toward the massive Thirring model

[`tools/FilledSeaBench.java`](../../tools/FilledSeaBench.java). Measured, not in Lean.

**Two flavours, found on the way.** Without the meeting, the walk splits into two sublattices, `x + t` even and
`x + t` odd, that never touch. This is rung 0's doubling: each sublattice is a Dirac fermion of its own.

Bisio et al.'s meeting sits between the half-shifts. It pairs mode 0 from site `x + 1` with mode 1 at `x`. Those are
the outputs of the coins at `x + 1` and `x`, which lie on different sublattices. So that meeting couples only one
flavour's left-mover to the other flavour's right-mover. This is why, in the two-body runs above, pairs at one parity
of relative distance never interact. In the continuum, that walk is a two-flavour model with only an inter-flavour
current–current coupling, not the one-flavour massive Thirring model. This is argued from the tick's wiring, not run.

**The one-flavour walk.** Put the meeting on the coin's own pair instead. The two commute
(`thirring_comm_fock`), so each tick is `fock(C)·thirring(z)` on every site, then both shifts. Now the sublattices
stay apart, and each is the massive Thirring model on its own.

One sublattice is a ring of `N` qubits: mode 1 at site `x` is qubit `x`, and mode 0 at site `x` is qubit `x + 1`. A
tick is one layer of a brickwork on the bonds `(x, x + 1)` with `x + t` even. The gate on each bond is
`g = fSWAP·fock(C)·thirring(z)`. In the basis `|00⟩, |01⟩, |10⟩, |11⟩`, and up to `e^{−iχ/2}`, it is

```
1,   [i·sin μ, cos μ; cos μ, i·sin μ],   −e^{iχ}
```

Part 1 of the bench runs two particles through the first-quantized walk and through this brickwork. They agree to
`2·10⁻¹⁵` for 6 ticks at three masses and couplings, with no weight leaking off the sublattice.

After a per-particle phase rotation and a parity flip, `g` is Aleiner's gate with `α = π/2 − μ` and `2ϕ = −χ`
(arXiv:2107.05715). That is the fSim circuit, which he solves by Bethe ansatz. It is also, near `α = π/2`, the
light-cone lattice of Destri and de Vega, whose continuum is the massive Thirring / sine-Gordon model.

**The reference.** Aleiner's relation at `α = π/2` is `tan ϕ = cot η`. Read as the six-vertex anisotropy, with
`γ = π − η` for our sign of the quasi-energy, it gives `γ = π/2 + |χ|/2` on the attractive side. Hegedűs's
dictionary (arXiv:1705.00319) then gives:

* `β²/8π = 1 − γ/π`, so `β² = 4π` at `χ = 0`, the free-fermion point, as it must be;
* `p = π/γ − 1 = (π − |χ|)/(π + |χ|)`;
* the standard sine-Gordon breathers, of mass `M_n = 2M·sin(nπp/2)` for `n < 1/p` (not taken from that paper).

That is the prediction, with no fitted constant. The identification of `γ` with `χ` is ours, assembled from the two
papers, not quoted.

**The run.** It is exact diagonalization of two ticks, `U = U_o U_e`, per particle number and momentum of the
translation by two qubits. The quasi-energy is `E = 2ω`. A Floquet spectrum fills the whole circle, so no level is read
by its place on it. Instead, these states are built as Slater determinants at `χ = 0` and followed by eigenvector
overlap, each to its own eigenspace, with `E` unwrapped:

* the free vacuum, the lower band filled;
* one particle and one hole at the band edges;
* the lowest particle–hole pairs at rest.

The fermion mass is `M = (particle + hole)/2`. The split between them is exactly the chemical potential `−χ` that the
gate's `|11⟩` phase adds per particle. Rings of 10 and 14 qubits have an odd number of momenta, so no level sits on
the band edge `E = π`.

| `χ` | prediction `M₁/M` (`M₂`…) | `N = 14`, `μ = 0.5` | `N = 14`, `μ = 0.3` | `N = 14`, `μ = 0.2` | `N = 10`, `μ = 0.2` |
|---|---|---|---|---|---|
| −0.5 | 1.8168 | 1.8161 | 1.7765 | 1.7159 | 1.6311 |
| −1.0 | 1.4517 | 1.5247 | 1.5115 | 1.4725 | 1.3879 |
| −π/2 | 1.0000, 1.7321 | 1.1652, 1.7900 | 1.1563, 1.8883 | 1.1501, 1.9807 | 1.1323, 2.1547 |
| −2.0 | 0.6835, 1.2847, 1.7311, 1.9692 | 0.9089, 1.4808 | 0.8991, 1.5489 | 0.8967, 1.5773 | 0.9226, 1.6469 |
| +0.5 | none | 2.15 (above 2M) | 2.31 | 2.54 | 2.82 |

* **The attractive side is `χ < 0`.** At `χ = +0.5` the lowest pair stays above `2M` at every size and mass: no
  bound state on the repulsive side, as for the breathers. This is unlike the empty state, where both signs bind.
* **Weak coupling agrees.** At `χ = −0.5` the bound state sits at `1.8161 M` against `1.8168 M` (`μ = 0.5`,
  `N = 14`). There the correlation length is short against the ring: `M = 1.2502` per two ticks, against 1.2490 at
  `N = 10`. At smaller `μ` the ring is too short, and the value climbs toward the prediction with `N`: 1.631 at
  `N = 10` and 1.716 at `N = 14`, at `μ = 0.2`.
* **`χ = −1` is within 1.4%** (1.4725 against 1.4517 at `μ = 0.2`, `N = 14`). It lies between a lattice error that
  pushes up at large `μ` and a finite-size error that pushes down at small `μ`.
* **Strong coupling does not agree at these sizes.** At `χ = −π/2` and `−2` the first breather is 15% and 31% high. The
  measured `M₂/M₁` (1.76 at `χ = −2`) fits a sine-Gordon spectrum with `p ≈ 0.30`, not the predicted 0.22. Neither
  smaller `μ` nor `N = 14` against `N = 10` closes the gap. The renormalized mass also grows with the attraction, to
  `M ≈ 1.2` per two ticks at `μ = 0.2`, `χ = −2`, so these points are close to the lattice scale.
* So three explanations were open, and these sizes cannot tell them apart (the Bethe ansatz below settles it: the
  first):
  * lattice and finite-size errors;
  * the identification `γ(χ)` holding only near `χ = 0`;
  * a misread branch.

### The filled sea by Bethe ansatz

[`tools/BetheBench.java`](../../tools/BetheBench.java), which reuses the exact runs of `FilledSeaBench`. Measured,
not in Lean.

**The equations, matched to the walk.** Our gate is Aleiner's with `α = μ − π/2` and `ϕ = χ/2`, and `U = (−1)^n U_A`
on `n` particles, so `E = −E_A − nπ`. The fermion ring adds a twist `(−1)^{n−1}`. A root `v` lies on one of two lines:

* `Im v = π/2` carries the lower band, with `q` in `(−2η, 2η)`;
* `Im v = 0` carries the upper band, with `q` in `(2η, 4π − 2η)`.

The two lines meet at `Re v = ±∞`, where `q = ±2η`.

Part 1 solves every one- and two-particle state with real parts on the two lines, on a ring of 10 qubits, at four
masses and couplings. Every solution lies on an exact level to `2·10⁻¹³`: all 10 one-particle states, and 40 to 44 of
the 45 two-particle states. The rest are strings.

**The sea, the fermion and the first breather.** Part 2 builds three states at `χ = 0`, where the roots are free:

* the vacuum: `N/2` roots on the lower line;
* the hole: the vacuum with the root at `q = 0` removed;
* the particle–hole pair at rest: that root moved to the upper line.

It follows each to the target `χ`. Then `M = E_hole − E_vac − χ` and `M₁ = E_ph − E_vac`. On the rings of 10 and 14
qubits these equal the exact diagonalization to every printed digit, at the eleven points where both have a value,
including `χ = −π/2` and `−2`. The twelfth, `μ = 0.5`, `χ = −2`, has `M ≈ 2.1` per two ticks, at the lattice scale, and
the continuation loses it there.

The roots are followed on fixed lines. At strong coupling, two of the hole's outermost roots run off to `±∞` and come
back on the upper line. There they are carried through the meeting point in the coordinate `q` itself. That crossing
is the only line change any of these states makes.

**Large rings.** Part 3 sizes the rings to `L·M = 30, 45, 68` and `100`, with `L = N/2` roots, up to `N = 2146`
qubits. At fixed `μ`, `M₁/M` drifts as `1/L` rather than exponentially. A polynomial in `1/L` through the last three
sizes takes it to `L → ∞`, and a polynomial in `μ` through `μ = 0.1, 0.05, 0.025` takes it to `μ → 0`:

| `χ` | `μ = 0.1` | `μ = 0.05` | `μ = 0.025` | `μ → 0` | sine-Gordon `2 sin(πp/2)` | `p` implied | `p` predicted |
|---|---|---|---|---|---|---|---|
| −0.5 | 1.81777 | 1.81718 | 1.81694 | 1.81674 | 1.81681 | 0.72534 | 0.72539 |
| −1.0 | 1.45927 | 1.45474 | 1.45285 | 1.45121 | 1.45167 | 0.51688 | 0.51709 |
| −π/2 | 1.02207 | 1.00976 | 1.00414 | 0.99887 | 1.00000 | 0.33292 | 0.33333 |
| −2.0 | 0.71829 | 0.69990 | 0.69093 | 0.68210 | 0.68348 | 0.22157 | 0.22203 |

* **Strong coupling agrees.** The exact rings' 15% and 31% excesses at `χ = −π/2` and `−2` were lattice and
  finite-size error. In the continuum, the first breather sits at sine-Gordon's mass to 0.1% and 0.2%.
* **The remaining gaps shrink with `μ`.** Extrapolating from `μ = 0.2, 0.1, 0.05` gave −0.01%, −0.09%, −0.26% and
  −0.43%; adding `μ = 0.025` gives −0.00%, −0.03%, −0.11% and −0.20%. So what is left reads as extrapolation error, not
  as a shift in `p`.
* **The identification holds at every coupling run.** That is `γ = π/2 + |χ|/2`, so `p = (π − |χ|)/(π + |χ|)`, with no
  fitted constant. The two other explanations, an identification valid only near `χ = 0` and a misread branch, are
  ruled out.
* **The `1/L` drift.** A massive theory would converge exponentially in `L·M`. So the lattice keeps a gapless mode
  somewhere, which these runs do not identify.

**The higher breathers.** A random search over zero-momentum solutions of the complex Bethe equations on 10 qubits
turns up the configuration. The lower state of the pair that the coupling splits off the free `±k₁` particle–hole states is
a 2-string centred on line 0 at `x = 0`, with members near `±iη/2`, over a sea of `L − 2` roots on the lower line.
The first breather is the same with a 1-string: one root on line 0 at `0`.

So the `n`-th breather at rest is taken to be an `n`-string centred on line 0, over a sea of `L − n` roots. On every
exact solution, the sea's quantum numbers are consecutive and end at the vacuum's top one. Part 2b solves the sea
with that rule against an ideal string, spaced exactly by `η`, and checks it against the exact complex solution.

* **The exact solutions are the exact diagonalization's states.** At `μ = 0.2`, the 2-string gives 2.15468 M and
  1.98073 M at `χ = −π/2`, on 10 and 14 qubits, and 1.64689 M and 1.57732 M at `χ = −2`. These are the tracked levels
  of `FilledSeaBench`.
* **The 1-string reproduces the particle–hole pair** to every digit on small rings, and to `10⁻¹²` on large ones.
* **The ideal string becomes exact.** Its distance from the exact one falls about twofold per two cells, from
  `6·10⁻²` at 10 qubits to `7·10⁻³` at 22 for `n = 2`, and from `1.4·10⁻¹` to `3.5·10⁻³` for `n = 3`. On rings this
  small the exact solver cannot hold the 4-string.

Part 3 then solves ideal strings on the same large rings as the first breather, for every `n < 1/p`:

| `χ` | `n` | `μ = 0.1` | `μ = 0.05` | `μ = 0.025` | `μ → 0` | sine-Gordon `2 sin(nπp/2)` | gap |
|---|---|---|---|---|---|---|---|
| −π/2 | 1 | 1.02207 | 1.00976 | 1.00414 | 0.99887 | 1.00000 | −0.11% |
| −π/2 | 2 | 1.74015 | 1.73652 | 1.73415 | 1.73141 | 1.73205 | −0.04% |
| −2.0 | 1 | 0.71829 | 0.69990 | 0.69093 | 0.68210 | 0.68348 | −0.20% |
| −2.0 | 2 | 1.32264 | 1.30385 | 1.29366 | 1.28292 | 1.28465 | −0.13% |
| −2.0 | 3 | 1.74556 | 1.74029 | 1.73586 | 1.73023 | 1.73115 | −0.05% |
| −2.0 | 4 | 1.96590 | 1.96923 | 1.96962 | 1.96917 | 1.96920 | −0.00% |

So the walk's filled sea carries the whole sine-Gordon breather tower, with as many breathers as sine-Gordon at each
coupling, at its masses, and with no fitted constant. At finite size the fourth breather sits on the threshold: 2.0004 M
on 354 qubits at `μ = 0.05`. It goes below `2M` only once extrapolated in `L`.

### Next

1. ~~The many-fermion 1 + 1D walk as a qubit circuit~~: done above, measured. A Lean statement on `2N` qubits is
   still open.
2. ~~The cost ledger, and free evolution as matchgates at every angle~~: done above.
3. ~~The walk in 3 + 1D~~: done above, one particle, the Dirac pair, and many fermions in Jordan–Wigner order. Open:
   a local encoding with auxiliary fermions, and a Lean statement on `2N` modes, which the Majorana argument also
   needs.
4. ~~A first interaction that leaves the matchgate class~~: the Thirring walk, done above, with its two-particle
   bound states converging to the continuum on the empty state at second order, and the filled sea started: with the
   meeting on the coin's pair the walk is two copies of the fSim / light-cone circuit, breathers on the side `χ < 0`
   only, and by Bethe ansatz on rings up to 2146 qubits the first breather converging to sine-Gordon's mass at
   every coupling run, to 0.2% at `χ = −2`, and the higher breathers as `n`-strings, the whole tower within 0.2%.
   Open: a Lean statement of the brickwork mapping, and the Thirring meeting in 3 + 1D.

## References

* I. Bialynicki-Birula, *Weyl, Dirac, and Maxwell equations on a lattice as unitary cellular automata*, Phys. Rev. D
  49 (1994).
* D. A. Meyer, *From quantum cellular automata to quantum lattice gases*, J. Stat. Phys. 85 (1996).
* A. Bisio, G. M. D'Ariano, A. Tosini, *Quantum field as a quantum cellular automaton: the Dirac free evolution in one
  dimension*, Ann. Phys. 354 (2015).
* A. Bisio et al., *Free quantum field theory from quantum cellular automata: derivation of Weyl, Dirac and Maxwell
  quantum cellular automata*, arXiv:1601.04832 (2016).
* P. Arrighi, C. Bény, T. Farrelly, *A quantum cellular automaton for one-dimensional QED*, Quantum Inf. Process. 19
  (2020).
* J. Kogut, L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*, Phys. Rev. D 11 (1975).
* S. P. Jordan, K. S. M. Lee, J. Preskill, *Quantum algorithms for quantum field theories*, Science 336 (2012).
* E. A. Martinez et al., *Real-time dynamics of lattice gauge theories with a few-qubit quantum computer*, Nature 534
  (2016).
* L. G. Valiant, *Quantum circuits that can be simulated classically in polynomial time*, SIAM J. Comput. 31 (2002);
  B. M. Terhal, D. P. DiVincenzo, *Classical simulation of noninteracting-fermion quantum circuits*, Phys. Rev. A 65
  (2002); R. Jozsa, A. Miyake, *Matchgates and classical simulation of quantum circuits*, Proc. R. Soc. A 464
  (2008).
* S. B. Bravyi, A. Yu. Kitaev, *Fermionic quantum computation*, Ann. Phys. 298 (2002); F. Verstraete, J. I. Cirac,
  *Mapping local Hamiltonians of fermions to local Hamiltonians of spins*, J. Stat. Mech. (2005).
* A. Bisio, G. M. D'Ariano, P. Perinotti, A. Tosini, *The Thirring quantum cellular automaton*, Phys. Rev. A 97
  (2018), arXiv:1711.03920; A. Bisio, G. M. D'Ariano, N. Mosco, P. Perinotti, A. Tosini, *Solutions of a two-particle
  interacting quantum walk*, arXiv:1804.08508 (2018).
* I. L. Aleiner, *Bethe ansatz solutions for certain periodic quantum circuits*, arXiv:2107.05715 (2021).
* C. Destri, H. J. de Vega, *Light-cone lattice approach to fermionic theories in 2D: the massive Thirring model*,
  Nucl. Phys. B 290 (1987).
* Á. Hegedűs, *Lattice approach to finite volume form-factors of the massive Thirring (sine-Gordon) model*,
  arXiv:1705.00319 (2017).
* S. Coleman, *Quantum sine-Gordon equation as the massive Thirring model*, Phys. Rev. D 11 (1975).
* H. Bergknoff, H. B. Thacker, *Structure and solution of the massive Thirring model*, Phys. Rev. D 19 (1979).
