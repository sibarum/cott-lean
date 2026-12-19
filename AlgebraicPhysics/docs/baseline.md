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
| 1 | many fermions; the Dirac/Weyl walk in 3 + 1D | fermion encodings beyond 1D (Jordan–Wigner is nonlocal there; Bravyi–Kitaev 2002, Verstraete–Cirac 2005), isotropy, doublers | next |
| 2 | U(1) gauge field in 1 + 1D: the Schwinger model | pair production, string breaking, chiral condensate; exact diagonalization at small `N` (run on trapped ions: Martinez et al. 2016) | |
| 3 | QED as a walk in 3 + 1D | Coulomb's law, emission, tree-level scattering | |
| 4 | non-abelian SU(2), SU(3), with truncated links | confinement in small volumes | |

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

**Not yet**: many particles. In second quantization the same coin acts on a site's two modes as
`exp(iμ(XX + YY)/2)`, which is Clifford only at `μ ∈ {0, π/2}` (established: `μ = π/4` is `√iSWAP`, which is not
Clifford). So the one-particle and many-particle readings sort the masses differently, and free fermions are
classically cheap at any angle anyway. Rung 1 starts there: the multi-fermion walk, its encoding, and where the cost
ledger puts interactions.

## Rung 1, the next steps

1. The many-fermion 1 + 1D walk as a qubit circuit: Jordan–Wigner on a line, the coin as a two-mode gate, and a Lean
   statement that the one-particle sector of the circuit is `DiracWalk.step`.
2. The cost ledger for it: which gates are Clifford, which are matchgates, and a proof that free evolution stays in
   the matchgate class at every angle.
3. The walk in 3 + 1D (the Weyl walk of Bisio, D'Ariano and Tosini), over ℤ[i] or ℤ[ζ₁₂], with its light cone and
   dispersion, and its isotropy compared with the continuum at the same size.
4. A first interaction, the simplest that leaves the matchgate class, so the ledger has a nonzero magic count to read.

## References

* I. Bialynicki-Birula, *Weyl, Dirac, and Maxwell equations on a lattice as unitary cellular automata*, Phys. Rev. D
  49 (1994).
* D. A. Meyer, *From quantum cellular automata to quantum lattice gases*, J. Stat. Phys. 85 (1996).
* A. Bisio, G. M. D'Ariano, A. Tosini, *Quantum field as a quantum cellular automaton: the Dirac free evolution in one
  dimension*, Ann. Phys. 354 (2015).
* P. Arrighi, C. Bény, T. Farrelly, *A quantum cellular automaton for one-dimensional QED*, Quantum Inf. Process. 19
  (2020).
* J. Kogut, L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*, Phys. Rev. D 11 (1975).
* S. P. Jordan, K. S. M. Lee, J. Preskill, *Quantum algorithms for quantum field theories*, Science 336 (2012).
* E. A. Martinez et al., *Real-time dynamics of lattice gauge theories with a few-qubit quantum computer*, Nature 534
  (2016).
* L. G. Valiant, *Quantum circuits that can be simulated classically in polynomial time*, SIAM J. Comput. 31 (2002);
  B. M. Terhal, D. P. DiVincenzo, *Classical simulation of noninteracting-fermion quantum circuits*, Phys. Rev. A 65
  (2002).
* S. B. Bravyi, A. Yu. Kitaev, *Fermionic quantum computation*, Ann. Phys. 298 (2002); F. Verstraete, J. I. Cirac,
  *Mapping local Hamiltonians of fermions to local Hamiltonians of spins*, J. Stat. Mech. (2005).
