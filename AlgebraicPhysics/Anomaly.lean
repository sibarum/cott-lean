import AlgebraicPhysics.Charge12

/-!
# Where 3(B − L) comes from: anomaly cancellation

`Charge12.lean` searched the charges `α·3(B − L) + β·6Y` and found `3(B − L)` the only vector-like `Z12` charge.
The span of `3(B − L)` and `6Y` was put in by hand. This file derives it, then derives `3(B − L)` inside it.

## The input

One generation of fermions with their color and isospin, and a right-handed neutrino: `Q_L` (3 colors, a doublet),
`u_R`, `d_R` (3 colors), `L_L` (a doublet), `e_R`, `ν_R`. A charge is one integer per field, the same in every
generation. The established requirement on a gauged charge `z` is that it is free of anomalies: with color, with
isospin, with gravity, with hypercharge, and with itself. Each is an integer sum over the fields, left-handed fields
counted `+`, right-handed `−`, weighted by how many components carry the charge. No charge value is input.

## What is proved

* `lattice_iff`: **the anomaly-free charges are a lattice of rank 2**. The four conditions linear in `z` (color²,
  isospin², gravity², hypercharge²) hold exactly when `z = a·6Y + b·T`, with integers `a`, `b` and
  `T = (3(B − L) − 6Y)/3`, which is `0` on the doublets, `∓1` on the right-handed singlets and `−1` on the Higgs.
  The two nonlinear conditions then hold on the whole lattice (`lattice_nonlinear`). The span that `Charge12.lean`
  assumed is the anomaly-free lattice, and over the integers it is slightly larger than the span of `3(B − L)` and
  `6Y`.
* `vector_iff`, `vector_bl`: **the vector-like direction is `3(B − L)`**. A charge that is the same on both halves
  of every Dirac fermion, as the tessarine vector phase `i` is, cancels every anomaly except isospin², and isospin²
  says the lepton's charge is `−3` times the quark's. The integer vector-like anomaly-free charges are the multiples
  of `3(B − L)`: quark `1`, lepton `−3`. The `3` is the number of colors.
* `majorana_hypercharge`: **the direction that allows a Majorana mass is `6Y`**. A mass term `ν_R ν_R` needs
  `z(ν_R) = 0`, which leaves the multiples of `6Y`. This is the known result that a right-handed neutrino with a
  Majorana mass quantizes hypercharge.
* `colors`: **why `Z6`, why Eisenstein**. With `N` colors the isospin² condition makes the lepton `−N` times the
  quark. The generator's unit in `Z_{2N}` is a primitive root on quarks and `ζ^(−N) = −1` on leptons, for every `N`.
  Its sign is fermion parity on every field exactly when `N` is odd, and `Z_{2N}` splits as `Z2 × Z_N` (parity times
  `N`-ality) exactly when `N` is odd. For `N = 3` that group is `Z6`, the Eisenstein units of `Center.lean`. The vector
  phase `i^(3(B − L))` of `Charge12.lean` is `i` on every fermion exactly when `N ≡ 3 mod 4`.
* `z12_vector_lattice`, `z12_axial_lattice`: `Charge12.lean`'s search, redone over the derived lattice: the only
  vector-like `Z12` charge with fermion parity as its sixth power and triality as its fourth is `6Y + 3T = 3(B − L)`,
  up to the choice of `i` or `−i`, and the only axial one is `6Y + 9T = X`.

**What is input, not result.** The fields and their color and isospin, anomaly cancellation (an established
requirement, not proved here from the lattice), and, for `3(B − L)`, that the charge acts the same on both halves.
Which phase acts on both halves is the open link to the pairs: `Gauge.lean` and `Lattice12.lean` gauge exactly that
one, the tessarine `i`.
-/

namespace AlgebraicPhysics.Anomaly

open Charge12

/-! ## Charges and anomalies -/

/-- A charge on one generation: `Q_L, u_R, d_R, L_L, e_R, ν_R`. -/
@[ext] structure Ch where
  Q : ℤ
  u : ℤ
  d : ℤ
  L : ℤ
  e : ℤ
  n : ℤ
  deriving DecidableEq

/-- Hypercharge, `6Y`. -/
def y6 : Ch := ⟨1, 4, -2, -3, -6, 0⟩

/-- `3(B − L)`. -/
def bl3 : Ch := ⟨1, 1, 1, -3, -3, -3⟩

/-- `T = (3(B − L) − 6Y)/3`: `0` on the doublets, `−1` on `u_R` and `ν_R`, `1` on `d_R` and `e_R`. -/
def T : Ch := ⟨0, -1, 1, 0, 1, -1⟩

def comb (a b : ℤ) : Ch := ⟨a + 0 * b, 4 * a - b, -2 * a + b, -3 * a, -6 * a + b, -b⟩

theorem comb_def (a b : ℤ) : comb a b = ⟨a * y6.Q + b * T.Q, a * y6.u + b * T.u, a * y6.d + b * T.d,
    a * y6.L + b * T.L, a * y6.e + b * T.e, a * y6.n + b * T.n⟩ := by
  ext <;> simp [comb, y6, T] <;> ring

theorem bl3_eq : bl3 = comb 1 3 := by decide

/-- Color²: the colored fields, `Q_L` with its two isospin components. -/
def aSU3 (z : Ch) : ℤ := 2 * z.Q - z.u - z.d

/-- Isospin²: the doublets, `Q_L` with its three colors. -/
def aSU2 (z : Ch) : ℤ := 3 * z.Q + z.L

/-- Gravity²: every component. -/
def aGrav (z : Ch) : ℤ := 6 * z.Q - 3 * z.u - 3 * z.d + 2 * z.L - z.e - z.n

/-- Hypercharge², divided by 6. -/
def aYY (z : Ch) : ℤ := z.Q - 8 * z.u - 2 * z.d + 3 * z.L - 6 * z.e

/-- Hypercharge × charge². -/
def aYzz (z : Ch) : ℤ := 6 * z.Q ^ 2 - 12 * z.u ^ 2 + 6 * z.d ^ 2 - 6 * z.L ^ 2 + 6 * z.e ^ 2

/-- Charge³. -/
def aZZZ (z : Ch) : ℤ := 6 * z.Q ^ 3 - 3 * z.u ^ 3 - 3 * z.d ^ 3 + 2 * z.L ^ 3 - z.e ^ 3 - z.n ^ 3

def linearFree (z : Ch) : Prop := aSU3 z = 0 ∧ aSU2 z = 0 ∧ aGrav z = 0 ∧ aYY z = 0

def anomalyFree (z : Ch) : Prop := linearFree z ∧ aYzz z = 0 ∧ aZZZ z = 0

/-- Hypercharge itself is anomaly free, with itself as the hypercharge. -/
theorem y6_free : anomalyFree y6 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-! ## The anomaly-free lattice -/

/-- **The four linear conditions cut out the lattice spanned by `6Y` and `T`.** -/
theorem lattice_iff (z : Ch) : linearFree z ↔ ∃ a b : ℤ, z = comb a b := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [aSU3, aSU2, aGrav, aYY] at h1 h2 h3 h4
    refine ⟨z.Q, 4 * z.Q - z.u, ?_⟩
    ext <;> simp only [comb] <;> omega
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aSU3, aSU2, aGrav, aYY, comb] <;> ring

/-- **The two nonlinear conditions hold on the whole lattice.** -/
theorem lattice_nonlinear (a b : ℤ) : aYzz (comb a b) = 0 ∧ aZZZ (comb a b) = 0 := by
  constructor <;> simp only [aYzz, aZZZ, comb] <;> ring

theorem anomalyFree_iff (z : Ch) : anomalyFree z ↔ ∃ a b : ℤ, z = comb a b := by
  constructor
  · exact fun h => (lattice_iff z).1 h.1
  · rintro ⟨a, b, rfl⟩
    exact ⟨(lattice_iff _).2 ⟨a, b, rfl⟩, lattice_nonlinear a b⟩

/-- `T` is the lattice's second basis vector, a third of `3(B − L) − 6Y`. -/
theorem T_eq : 3 * T.u = bl3.u - y6.u ∧ comb 0 1 = T := by decide

/-! ## The vector-like direction -/

/-- A vector-like charge: `q` on every quark field, `l` on every lepton field. -/
def vec (q l : ℤ) : Ch := ⟨q, q, q, l, l, l⟩

/-- Vector-like charges cancel color², gravity² and charge³ by themselves, left against right. -/
theorem vector_auto (q l : ℤ) : aSU3 (vec q l) = 0 ∧ aGrav (vec q l) = 0 ∧ aZZZ (vec q l) = 0 ∧
    aYzz (vec q l) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aSU3, aGrav, aZZZ, aYzz, vec] <;> ring

/-- **Isospin² is what is left, and it says the lepton is `−3` times the quark.** -/
theorem vector_iff (q l : ℤ) : anomalyFree (vec q l) ↔ l = -3 * q := by
  constructor
  · rintro ⟨⟨-, h, -, -⟩, -, -⟩
    simp only [aSU2, vec] at h; omega
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [aSU3, aSU2, aGrav, aYY, aYzz, aZZZ, vec] <;> ring

/-- **The vector-like anomaly-free charges are the multiples of `3(B − L)`.** -/
theorem vector_bl (z : Ch) (hv : z.u = z.Q ∧ z.d = z.Q ∧ z.e = z.L ∧ z.n = z.L) :
    anomalyFree z ↔ ∃ q : ℤ, z = ⟨q * bl3.Q, q * bl3.u, q * bl3.d, q * bl3.L, q * bl3.e, q * bl3.n⟩ := by
  obtain ⟨hu, hd, he, hn⟩ := hv
  have hz : z = vec z.Q z.L := by ext <;> simp [vec, hu, hd, he, hn]
  rw [hz, vector_iff]
  constructor
  · intro h; exact ⟨z.Q, by ext <;> simp [vec, bl3, h] <;> ring⟩
  · rintro ⟨q, hq⟩
    have h1 := congrArg Ch.Q hq; have h2 := congrArg Ch.L hq
    simp [vec, bl3] at h1 h2; omega

/-! ## The Majorana direction -/

/-- **A Majorana mass for `ν_R` leaves only hypercharge.** -/
theorem majorana_hypercharge (z : Ch) :
    (anomalyFree z ∧ z.n = 0) ↔ ∃ a : ℤ, z = comb a 0 := by
  rw [anomalyFree_iff]
  constructor
  · rintro ⟨⟨a, b, rfl⟩, h⟩
    simp only [comb] at h
    exact ⟨a, by rw [show b = 0 by omega]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, 0, rfl⟩, by simp [comb]⟩

/-- The Yukawa couplings of the Higgs are consistent on the whole lattice: the Higgs charge read from the up quark,
the down quark and the electron agree. -/
theorem yukawa_lattice (a b : ℤ) :
    let z := comb a b
    z.u - z.Q = z.Q - z.d ∧ z.u - z.Q = z.L - z.e ∧ z.n - z.L = z.u - z.Q := by
  simp only [comb]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## The number of colors -/

/-- With `N` colors, isospin² is `N·q + l`. -/
def aSU2N (N q l : ℤ) : ℤ := N * q + l

/-- **Why `Z6`.** With `N` colors the vector-like generator is quark `1`, lepton `−N`. Its lepton charge is odd, so its
sign is fermion parity on every fermion, exactly when `N` is odd; it is `0` mod `N`, so the quark charge mod `N` is
`N`-ality, for every `N`; and it is `≡ 1 mod 4`, so the vector phase `i` is uniform on fermions, exactly when
`N ≡ 3 mod 4`. -/
theorem colors (N : ℤ) :
    aSU2N N 1 (-N) = 0 ∧ ((-N) % 2 = 1 ↔ N % 2 = 1) ∧ (-N) % N = 0 ∧ ((-N) % 4 = 1 ↔ N % 4 = 3) := by
  refine ⟨by simp [aSU2N], by omega, by simp, by omega⟩

/-- `Z_{2N}` is `Z2 × Z_N`, parity times `N`-ality, exactly when `N` is odd: the residues of an integer mod 2 and mod
`N` determine it mod `2N` for odd `N`, and for `N = 2` they do not. -/
theorem split_odd (N : ℕ) (hN : N % 2 = 1) (x y : ℤ) (h2 : x % 2 = y % 2) (hN' : x % N = y % N) :
    x % (2 * N) = y % (2 * N) := by
  have hc : IsCoprime (2 : ℤ) N := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 N := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hN)
    simpa [Int.gcd] using this
  have h2' : (2 : ℤ) ∣ x - y := Int.ModEq.dvd h2.symm
  have hN'' : (N : ℤ) ∣ x - y := Int.ModEq.dvd hN'.symm
  have := hc.mul_dvd h2' hN''
  exact (Int.ModEq.symm (Int.modEq_of_dvd this))

theorem split_fails_even : (0 : ℤ) % 2 = 2 % 2 ∧ (0 : ℤ) % 2 = 2 % 2 ∧ (0 : ℤ) % 4 ≠ 2 % 4 := by decide

/-- For `N = 3` the generator's unit is the Eisenstein `T(1, 1)` on quarks and `−1` on leptons: `Z6`, the Eisenstein
units of `Center.lean`. -/
theorem eisenstein_three : eisPow T.«1» 1 = T.«1» ∧ eisPow T.«1» ((-3 : ℤ) % 6).toNat = T.«_0» := by decide

/-! ## The `Z12` search over the derived lattice -/

/-- `T` on the fields of `SpinSign.lean`. -/
def tch (f : FieldBL) : ℤ := (f.bl3 - f.y6) / 3

theorem tch_exact : ∀ f ∈ smBL, (f.bl3 - f.y6) % 3 = 0 := by decide

/-- The charge `a·6Y + b·T`, mod 12. -/
def lcharge (a b : ℤ) (f : FieldBL) : ℤ := (a * f.y6 + b * tch f) % 12

def lvector (a b : ℤ) : Bool := partners.all fun (l, r) => lcharge a b (field l) == lcharge a b (field r)
def laxial (a b : ℤ) : Bool := smBL.all fun f => f.f == 0 || (lcharge a b f - chirality f) % 4 == 0
def lparity (a b : ℤ) : Bool := smBL.all fun f => lcharge a b f % 2 == f.f
def ltriality (a b : ℤ) : Bool := smBL.all fun f => lcharge a b f % 3 == f.t

/-- **Vector-like over the anomaly-free lattice**: only `6Y + 3T = 3(B − L)`, and `7` times it (the choice of `−i`). -/
theorem z12_vector_lattice :
    (grid 12).filter (fun (a, b) => lvector a b && lparity a b && ltriality a b) = [(1, 3), (7, 9)] ∧
      smBL.map (lcharge 1 3) = smBL.map (fun f => f.bl3 % 12) := by decide

/-- **Axial over the anomaly-free lattice**: only `6Y + 9T`, the charge `X` of `Charge12.lean`. -/
theorem z12_axial_lattice :
    (grid 12).filter (fun (a, b) => laxial a b && lparity a b && ltriality a b) = [(1, 9)] ∧
      smBL.map (lcharge 1 9) = charges (7, 6) := by decide

end AlgebraicPhysics.Anomaly
