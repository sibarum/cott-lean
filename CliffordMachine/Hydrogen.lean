import CliffordMachine.Spectrum

/-!
# The hydrogen molecule

H₂ in a minimal basis is four qubits and fifteen Pauli strings, with only eight different numbers (`H2`). Three
`CNOT`s leave three qubits that no term flips, so tapering (`Ham.charpoly_taper`) cuts the `16 × 16` matrix into eight
blocks of one qubit (`H2.charpoly_blocks`), each solved by a square root (`charpoly_one`). The result is every level
in closed form, for every value of the eight numbers and so at every bond length (`H2.charpoly_levels`,
`H2.spectrum_eq`). Only one block needs its root: the others are sums of the coefficients.

Two bond lengths are worked out. At both, `ground` is the lowest level (`H2.near_isLeast`, `H2.far_isLeast`). At 5
bohr the triplet is less than 3 millihartree above it (`H2.far_gap`).

What is not proved: that the fifteen strings are the molecule, that is, the integrals and the Jordan–Wigner map. The
names of the levels (electrons, spin) are readings of the bits, not theorems. The coefficients come from
`tools/H2Terms.java`.
-/

namespace CliffordMachine

open Finset Matrix Polynomial

/-! ## One qubit -/

/-- The sign of a bit. -/
def sg (s : ZMod 2) : ℝ := if s = 0 then 1 else -1

theorem sg_zero : sg 0 = 1 := if_pos rfl
theorem sg_one : sg 1 = -1 := if_neg (by decide)

theorem Row.mat_sg {n : ℕ} (p : Bits n) (s : ZMod 2) : (⟨p, s⟩ : Row n).mat = (sg s : ℂ) • (⟨p, 0⟩ : Row n).mat := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s
  · simp [sg_zero]
  · have := Row.mat_neg p 0
    rw [zero_add] at this
    rw [this, sg_one]; simp

/-- A row on one qubit. -/
def one1 (u : Pauli1) (s : ZMod 2) : Row 1 := ⟨fun _ => u, s⟩

theorem prod_bit {M : Type*} [CommMonoid M] (f : ZMod 2 → M) : ∏ s, f s = f 0 * f 1 := Fin.prod_univ_two f

theorem one1_apply (u : Pauli1) (c b : Fin 1 → ZMod 2) : (one1 u 0).mat c b = cx (σ u (c 0) (b 0)) := by
  simp [Row.mat, decodeC, decode, Row.toPauli, one1, tensor_apply, show iu 0 = 1 from rfl]

/-- **One qubit is solved by a square root.** `c + A Z + B X` has the two levels with sum `2c` and product
`c² − A² − B²`. -/
theorem charpoly_one (c A B u v : ℝ) (hs : u + v = 2 * c) (hp : u * v = c ^ 2 - A ^ 2 - B ^ 2) :
    ((c : ℂ) • (one1 (0, 0) 0).mat + (A : ℂ) • (one1 (0, 1) 0).mat + (B : ℂ) • (one1 (1, 0) 0).mat).charpoly
      = (X - C (u : ℂ)) * (X - C (v : ℂ)) := by
  rw [← Matrix.charpoly_reindex (Equiv.funUnique (Fin 1) (ZMod 2))]
  have h0 : ∀ i : ZMod 2, (Equiv.funUnique (Fin 1) (ZMod 2)).symm i 0 = i := fun _ => rfl
  have he : Matrix.reindex (Equiv.funUnique (Fin 1) (ZMod 2)) (Equiv.funUnique (Fin 1) (ZMod 2))
      ((c : ℂ) • (one1 (0, 0) 0).mat + (A : ℂ) • (one1 (0, 1) 0).mat + (B : ℂ) • (one1 (1, 0) 0).mat)
      = (!![(c : ℂ) + A, (B : ℂ); (B : ℂ), (c : ℂ) - A] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, one1_apply, one1_apply, one1_apply, h0, h0, σ_I, σ_X, σ_Z]
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) i <;>
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) j <;>
      simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide] <;> rfl
  rw [he]
  refine (Matrix.charpoly_fin_two (!![(c : ℂ) + A, (B : ℂ); (B : ℂ), (c : ℂ) - A])).trans ?_
  rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
    show (c : ℂ) + A + (c - A) = (u : ℂ) + v by rw [add_add_sub_cancel]; exact_mod_cast (by linarith : c + c = u + v),
    show ((c : ℂ) + A) * (c - A) - B * B = (u : ℂ) * v by
      exact_mod_cast (by linarith [hp] : (c + A) * (c - A) - B * B = u * v), C_add, C_mul]
  ring

/-! ## The Hamiltonian -/

/-- The eight numbers of a Hamiltonian shaped like H₂'s in a minimal basis. Qubits `0, 1` are the bonding orbital with
spin up and down, `2, 3` the antibonding one, and a `1` is an electron (Jordan–Wigner). -/
structure H2 where
  /-- The constant, nuclear repulsion included. -/
  g : ℝ
  /-- `Z₀` and `Z₁`. -/
  a : ℝ
  /-- `Z₂` and `Z₃`. -/
  b : ℝ
  /-- `Z₀Z₁`. -/
  d : ℝ
  /-- `Z₀Z₂` and `Z₁Z₃`. -/
  e : ℝ
  /-- `Z₀Z₃` and `Z₁Z₂`. -/
  f : ℝ
  /-- `Z₂Z₃`. -/
  h : ℝ
  /-- The four strings that flip every qubit. -/
  k : ℝ

namespace H2

/-- The identity. -/
def I : Pauli1 := (0, 0)
/-- `X`. -/
def X : Pauli1 := (1, 0)
/-- `Y`. -/
def Y : Pauli1 := (1, 1)
/-- `Z`. -/
def Z : Pauli1 := (0, 1)

/-- The fifteen terms. -/
def ham (m : H2) : Ham 4 :=
  [(m.g, ⟨![I, I, I, I], 0⟩),
   (m.a, ⟨![Z, I, I, I], 0⟩), (m.a, ⟨![I, Z, I, I], 0⟩), (m.b, ⟨![I, I, Z, I], 0⟩), (m.b, ⟨![I, I, I, Z], 0⟩),
   (m.d, ⟨![Z, Z, I, I], 0⟩), (m.e, ⟨![Z, I, Z, I], 0⟩), (m.e, ⟨![I, Z, I, Z], 0⟩),
   (m.f, ⟨![Z, I, I, Z], 0⟩), (m.f, ⟨![I, Z, Z, I], 0⟩), (m.h, ⟨![I, I, Z, Z], 0⟩),
   (m.k, ⟨![X, Y, Y, X], 0⟩), (m.k, ⟨![Y, X, X, Y], 0⟩), (m.k, ⟨![X, X, Y, Y], 1⟩), (m.k, ⟨![Y, Y, X, X], 1⟩)]

/-- The Clifford circuit: three `CNOT`s from qubit `0`. After it, no term flips qubits `1`, `2` or `3`. -/
def circ (P : Row 4) : Row 4 :=
  ((P.act (.CNOT 0 1 (by decide))).act (.CNOT 0 2 (by decide))).act (.CNOT 0 3 (by decide))

/-- The one-qubit block left when qubits `1, 2, 3` are fixed at bits `s₁, s₂, s₃`. -/
def block (m : H2) (s₁ s₂ s₃ : ZMod 2) : Ham 1 :=
  (((((((m.ham.act (.CNOT 0 1 (by decide))).act (.CNOT 0 2 (by decide))).act (.CNOT 0 3 (by decide))).taper 3 s₃
    : Ham 3).taper 2 s₂ : Ham 2).taper 1 s₁ : Ham 1))

/-- What one term becomes. -/
def red (s₁ s₂ s₃ : ZMod 2) (P : Row 4) : Row 1 := (((circ P).taper 3 s₃ : Row 3).taper 2 s₂ : Row 2).taper 1 s₁

theorem eq_one1 (P : Row 1) (u : Pauli1) (s : ZMod 2) : P = one1 u s ↔ P.p 0 = u ∧ P.r = s :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Row.ext (funext fun j => by rw [Subsingleton.elim j 0]; exact h.1) h.2⟩

set_option maxRecDepth 20000 in
/-- The fifteen terms after the circuit and the tapering, for all eight sectors. -/
theorem red_eq : ∀ s₁ s₂ s₃ : ZMod 2,
    red s₁ s₂ s₃ ⟨![I, I, I, I], 0⟩ = one1 (0, 0) 0 ∧
    red s₁ s₂ s₃ ⟨![Z, I, I, I], 0⟩ = one1 (0, 1) 0 ∧ red s₁ s₂ s₃ ⟨![I, Z, I, I], 0⟩ = one1 (0, 1) s₁ ∧
    red s₁ s₂ s₃ ⟨![I, I, Z, I], 0⟩ = one1 (0, 1) s₂ ∧ red s₁ s₂ s₃ ⟨![I, I, I, Z], 0⟩ = one1 (0, 1) s₃ ∧
    red s₁ s₂ s₃ ⟨![Z, Z, I, I], 0⟩ = one1 (0, 0) s₁ ∧ red s₁ s₂ s₃ ⟨![Z, I, Z, I], 0⟩ = one1 (0, 0) s₂ ∧
    red s₁ s₂ s₃ ⟨![I, Z, I, Z], 0⟩ = one1 (0, 0) (s₁ + s₃) ∧ red s₁ s₂ s₃ ⟨![Z, I, I, Z], 0⟩ = one1 (0, 0) s₃ ∧
    red s₁ s₂ s₃ ⟨![I, Z, Z, I], 0⟩ = one1 (0, 0) (s₁ + s₂) ∧
    red s₁ s₂ s₃ ⟨![I, I, Z, Z], 0⟩ = one1 (0, 0) (s₂ + s₃) ∧
    red s₁ s₂ s₃ ⟨![X, Y, Y, X], 0⟩ = one1 (1, 0) (s₁ + s₂ + 1) ∧
    red s₁ s₂ s₃ ⟨![Y, X, X, Y], 0⟩ = one1 (1, 0) (s₃ + 1) ∧
    red s₁ s₂ s₃ ⟨![X, X, Y, Y], 1⟩ = one1 (1, 0) (s₂ + s₃) ∧
    red s₁ s₂ s₃ ⟨![Y, Y, X, X], 1⟩ = one1 (1, 0) s₁ := by
  simp only [eq_one1]; decide

/-- Every block is `c + A Z + B X`. -/
theorem block_mat (m : H2) (s₁ s₂ s₃ : ZMod 2) : (m.block s₁ s₂ s₃).mat =
    ((m.g + m.d * sg s₁ + m.e * (sg s₂ + sg (s₁ + s₃)) + m.f * (sg s₃ + sg (s₁ + s₂)) + m.h * sg (s₂ + s₃) : ℝ) : ℂ)
        • (one1 (0, 0) 0).mat
      + ((m.a * (1 + sg s₁) + m.b * (sg s₂ + sg s₃) : ℝ) : ℂ) • (one1 (0, 1) 0).mat
      + ((m.k * (sg (s₁ + s₂ + 1) + sg (s₃ + 1) + sg (s₂ + s₃) + sg s₁) : ℝ) : ℂ) • (one1 (1, 0) 0).mat := by
  have hb : m.block s₁ s₂ s₃ = m.ham.map fun t => (t.1, red s₁ s₂ s₃ t.2) := by
    simp only [block, Ham.act, Ham.taper, List.map_map]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := red_eq s₁ s₂ s₃
  have hs : ∀ u s, (one1 u s).mat = (sg s : ℂ) • (one1 u 0).mat := fun u s => Row.mat_sg _ s
  rw [hb]
  simp only [ham, List.map_cons, List.map_nil, Ham.mat_cons, Ham.mat_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15]
  rw [hs _ s₁, hs _ s₂, hs _ s₃, hs (0, 0) s₁, hs (0, 0) s₂, hs (0, 0) (s₁ + s₃), hs (0, 0) s₃, hs (0, 0) (s₁ + s₂),
    hs (0, 0) (s₂ + s₃), hs (1, 0) (s₁ + s₂ + 1), hs (1, 0) (s₃ + 1), hs (1, 0) (s₂ + s₃), hs (1, 0) s₁]
  push_cast
  module

/-- **Four qubits are eight blocks of one qubit**, with the whole spectrum. -/
theorem charpoly_blocks (m : H2) :
    m.ham.mat.charpoly = ∏ s₃, ∏ s₂, ∏ s₁, (m.block s₁ s₂ s₃).mat.charpoly := by
  rw [← Ham.charpoly_act m.ham (.CNOT 0 1 (by decide)), ← Ham.charpoly_act _ (.CNOT 0 2 (by decide)),
    ← Ham.charpoly_act _ (.CNOT 0 3 (by decide)), Ham.charpoly_taper 3 _ (by
      simp only [Ham.Frozen, ham, Ham.act, List.map_cons, List.map_nil, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide)]
  refine prod_congr rfl fun s₃ _ => ?_
  rw [Ham.charpoly_taper 2 _ (by
      simp only [Ham.Frozen, ham, Ham.act, Ham.taper, List.map_cons, List.map_nil, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (revert s₃; decide))]
  refine prod_congr rfl fun s₂ _ => ?_
  rw [Ham.charpoly_taper 1 _ (by
      simp only [Ham.Frozen, ham, Ham.act, Ham.taper, List.map_cons, List.map_nil, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (revert s₃ s₂; decide))]
  rfl

/-! ## The levels -/

/-- The one square root: half the distance between `ground` and `excited`. -/
noncomputable def root (m : H2) : ℝ := Real.sqrt ((2 * m.a - 2 * m.b) ^ 2 + (4 * m.k) ^ 2)

/-- Two electrons, mostly both in the bonding orbital: the lower root of the one block that needs a root. -/
noncomputable def ground (m : H2) : ℝ := m.g + m.d - 2 * m.e - 2 * m.f + m.h - m.root
/-- The upper root of the same block. -/
noncomputable def excited (m : H2) : ℝ := m.g + m.d - 2 * m.e - 2 * m.f + m.h + m.root
/-- One electron in each orbital, opposite spins: the upper combination (the open-shell singlet). -/
noncomputable def openS (m : H2) : ℝ := m.g - m.d - 2 * m.e + 2 * m.f - m.h + 4 * m.k
/-- One electron in each orbital, opposite spins: the lower combination (the triplet with spin projection `0`). -/
noncomputable def openT (m : H2) : ℝ := m.g - m.d - 2 * m.e + 2 * m.f - m.h - 4 * m.k
/-- One electron in each orbital, equal spins: the triplet with spin projection `±1`, so it occurs twice. -/
noncomputable def triplet (m : H2) : ℝ := m.g - m.d + 2 * m.e - 2 * m.f - m.h
/-- No electrons: the repulsion of the two nuclei. -/
noncomputable def empty (m : H2) : ℝ := m.g + m.d + 2 * m.e + 2 * m.f + m.h + (2 * m.a + 2 * m.b)
/-- Four electrons. -/
noncomputable def full (m : H2) : ℝ := m.g + m.d + 2 * m.e + 2 * m.f + m.h - (2 * m.a + 2 * m.b)
/-- One electron, in the antibonding orbital; twice, for its spin. -/
noncomputable def anti1 (m : H2) : ℝ := m.g + m.d - m.h + 2 * m.a
/-- Three electrons, the bonding orbital full; twice. -/
noncomputable def anti3 (m : H2) : ℝ := m.g + m.d - m.h - 2 * m.a
/-- One electron, in the bonding orbital; twice. -/
noncomputable def bond1 (m : H2) : ℝ := m.g - m.d + m.h + 2 * m.b
/-- Three electrons, the antibonding orbital full; twice. -/
noncomputable def bond3 (m : H2) : ℝ := m.g - m.d + m.h - 2 * m.b

/-- The sixteen levels, with their multiplicities. -/
noncomputable def levels (m : H2) : List ℝ :=
  [m.ground, m.excited, m.openS, m.openT, m.triplet, m.triplet, m.empty, m.full,
   m.anti1, m.anti1, m.anti3, m.anti3, m.bond1, m.bond1, m.bond3, m.bond3]

/-- **All sixteen levels, in closed form**, for every value of the eight numbers. -/
theorem charpoly_levels (m : H2) :
    m.ham.mat.charpoly = ((m.levels.map fun x : ℝ => Polynomial.X - C (x : ℂ)).prod : ℂ[X]) := by
  have hroot : m.root ^ 2 = (2 * m.a - 2 * m.b) ^ 2 + (4 * m.k) ^ 2 := Real.sq_sqrt (by positivity)
  have e : (1 : ZMod 2) + 1 = 0 := rfl
  rw [charpoly_blocks]
  simp only [prod_bit, block_mat, zero_add, add_zero, e, sg_zero, sg_one]
  rw [charpoly_one _ _ _ m.empty m.full (by rw [empty, full]; ring) (by rw [empty, full]; ring),
    charpoly_one _ _ _ m.bond1 m.bond3 (by rw [bond1, bond3]; ring) (by rw [bond1, bond3]; ring),
    charpoly_one _ _ _ m.anti1 m.anti3 (by rw [anti1, anti3]; ring) (by rw [anti1, anti3]; ring),
    charpoly_one _ _ _ m.openS m.openT (by rw [openS, openT]; ring) (by rw [openS, openT]; ring),
    charpoly_one _ _ _ m.anti1 m.anti3 (by rw [anti1, anti3]; ring) (by rw [anti1, anti3]; ring),
    charpoly_one _ _ _ m.triplet m.triplet (by rw [triplet]; ring) (by rw [triplet]; ring),
    charpoly_one _ _ _ m.ground m.excited (by rw [ground, excited]; ring)
      (by rw [ground, excited]; linear_combination -hroot),
    charpoly_one _ _ _ m.bond1 m.bond3 (by rw [bond1, bond3]; ring) (by rw [bond1, bond3]; ring)]
  simp only [levels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize Polynomial.X - C ((m.ground : ℝ) : ℂ) = t_ground
  generalize Polynomial.X - C ((m.excited : ℝ) : ℂ) = t_excited
  generalize Polynomial.X - C ((m.openS : ℝ) : ℂ) = t_openS
  generalize Polynomial.X - C ((m.openT : ℝ) : ℂ) = t_openT
  generalize Polynomial.X - C ((m.triplet : ℝ) : ℂ) = t_triplet
  generalize Polynomial.X - C ((m.empty : ℝ) : ℂ) = t_empty
  generalize Polynomial.X - C ((m.full : ℝ) : ℂ) = t_full
  generalize Polynomial.X - C ((m.anti1 : ℝ) : ℂ) = t_anti1
  generalize Polynomial.X - C ((m.anti3 : ℝ) : ℂ) = t_anti3
  generalize Polynomial.X - C ((m.bond1 : ℝ) : ℂ) = t_bond1
  generalize Polynomial.X - C ((m.bond3 : ℝ) : ℂ) = t_bond3
  ring

/-- **The spectrum** is exactly the sixteen levels. -/
theorem spectrum_eq (m : H2) (x : ℂ) : x ∈ spectrum ℂ m.ham.mat ↔ ∃ y ∈ m.levels, (y : ℂ) = x := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_levels, Polynomial.IsRoot.def,
    ← Polynomial.coe_evalRingHom, map_list_prod, List.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- When `f = e + k`, which spin symmetry of the molecule gives, the triplet's three levels agree. -/
theorem openT_eq_triplet (m : H2) (h : m.f = m.e + m.k) : m.openT = m.triplet := by
  rw [openT, triplet, h]; ring

/-! ## Two bond lengths

The numbers are STO-3G coefficients in hartree, rounded to ten places, with the nuclear repulsion in `g`. The
integrals behind them are not proved here. -/

/-- H₂ at 1.4 bohr, close to equilibrium. -/
def near : H2 where
  g := -0.0981562553
  a := 0.1712824929
  b := -0.2230402039
  d := 0.1686485211
  e := 0.1205765191
  f := 0.1658909978
  h := 0.1743738367
  k := 0.0453144787

/-- H₂ at 5 bohr, pulled apart. -/
def far : H2 where
  g := -0.5445160214
  a := 0.0498900452
  b := 0.0287094720
  d := 0.1202116855
  e := 0.0498903425
  f := 0.1218235935
  h := 0.1236774294
  k := 0.0719332510

theorem root_bounds (m : H2) (lo hi : ℝ) (h1 : 0 ≤ hi)
    (hl : lo ^ 2 ≤ (2 * m.a - 2 * m.b) ^ 2 + (4 * m.k) ^ 2) (hh : (2 * m.a - 2 * m.b) ^ 2 + (4 * m.k) ^ 2 ≤ hi ^ 2) :
    lo ≤ m.root ∧ m.root ≤ hi := ⟨Real.le_sqrt_of_sq_le hl, Real.sqrt_le_iff.2 ⟨h1, hh⟩⟩

theorem near_root : 0.80920701 ≤ near.root ∧ near.root ≤ 0.80920702 :=
  root_bounds _ _ _ (by norm_num) (by norm_num [near]) (by norm_num [near])

theorem far_root : 0.29083457 ≤ far.root ∧ far.root ≤ 0.29083458 :=
  root_bounds _ _ _ (by norm_num) (by norm_num [far]) (by norm_num [far])

/-- The ground energy at 1.4 bohr, to seven places. -/
theorem near_ground : -1.13727596 < near.ground ∧ near.ground < -1.13727593 := by
  obtain ⟨h1, h2⟩ := near_root
  simp only [ground]
  generalize near.root = R at *
  constructor <;> norm_num [near] <;> linarith

/-- The lowest real number in the spectrum is `ground`, if it is the lowest of the sixteen levels. -/
theorem isLeast_ground (m : H2) (h : ∀ y ∈ m.levels, m.ground ≤ y) :
    IsLeast {x : ℝ | (x : ℂ) ∈ spectrum ℂ m.ham.mat} m.ground :=
  ⟨(spectrum_eq m _).2 ⟨_, by simp [levels], rfl⟩, fun x hx => by
    obtain ⟨y, hy, e⟩ := (spectrum_eq m _).1 hx
    exact Complex.ofReal_injective e ▸ h y hy⟩

/-- **At 1.4 bohr the singlet `ground` is the ground state.** -/
theorem near_isLeast : IsLeast {x : ℝ | (x : ℂ) ∈ spectrum ℂ near.ham.mat} near.ground := by
  apply isLeast_ground
  obtain ⟨h1, h2⟩ := near_root
  simp only [levels, List.forall_mem_cons, ground, excited, openS, openT, triplet, empty, full, anti1, anti3, bond1,
    bond3]
  generalize near.root = R at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> norm_num [near] <;> linarith

/-- **At 5 bohr it still is.** -/
theorem far_isLeast : IsLeast {x : ℝ | (x : ℂ) ∈ spectrum ℂ far.ham.mat} far.ground := by
  apply isLeast_ground
  obtain ⟨h1, h2⟩ := far_root
  simp only [levels, List.forall_mem_cons, ground, excited, openS, openT, triplet, empty, full, anti1, anti3, bond1,
    bond3]
  generalize far.root = R at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> norm_num [far] <;> linarith

/-- **The trap.** At 5 bohr the triplet, an exact level, lies between 2.61 and 2.62 millihartree above the ground
state. An energy alone, known only to that accuracy, does not say which of the two a search has found. -/
theorem far_gap : 0.00261 < far.triplet - far.ground ∧ far.triplet - far.ground < 0.00262 := by
  obtain ⟨h1, h2⟩ := far_root
  simp only [ground, triplet]
  generalize far.root = R at *
  constructor <;> norm_num [far] <;> linarith

/-- At 1.4 bohr the same two are more than half a hartree apart. -/
theorem near_gap : 0.605 < near.triplet - near.ground := by
  obtain ⟨h1, h2⟩ := near_root
  simp only [ground, triplet]
  generalize near.root = R at *
  norm_num [near]; linarith

end H2

end CliffordMachine
