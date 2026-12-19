import AlgebraicPhysics.Reading
import AlgebraicPhysics.DiracWalk

/-!
# Rung 0 in the tessarines: what the algebra forces of the Dirac walk

The baseline paused at rung 1 to ask what the project's own algebra makes of a step known to be right
(`docs/units-and-readings.md`, the ledger of unforced bits). This file answers it for the one-body step of rung 0,
the 1 + 1D Dirac walk (`DiracWalk.lean`).

In 1 + 1D a site holds two complex amplitudes, a left-mover and a right-mover. That is exactly one tessarine: its two
halves `x₊`, `x₋` (`Spinor.lean`, `Reading.lean`). Read so, the walk is built from three things.

* **Translations, by the halves.** `step_eq`: the walk is `(1 + j)·T⁻¹ + (1 − j)·T` after the coin, twice
  `DiracWalk.step` on the halves. The zero divisors `1 ± j`, which `Reading.lean` justified as what makes a hidden
  quotient possible, are what send the two halves apart. The factor 2 is a scale, deferred like every other.
* **Multiplication by a tessarine cannot be the mass.** It acts on each half alone (`Reading.split_mul`), so it never
  mixes the movers: `no_mult_mass`.
* **The mass is the flip `j ↦ −j`.** `jflip` is a ring automorphism (`jflipHom`) that swaps the halves
  (`plus_jflip`, `minus_jflip`), and the coin is `n + i·m·jflip` (`coinT_halves`, `coinT_massCoin`). It commutes
  with the charge phase `i` (`coinT_charge`).

Then how much of that is forced.

* `aut_fix_i`: **the only ring automorphisms of the tessarines that fix `i` are the identity and `jflip`.** A
  charge-conserving step that is not a plain multiplication has to use `jflip`; there is nothing else for it to use.
* `coin_forced`: **every parity-symmetric coin `[p, q; q, p]` whose `C·C†` has no off-diagonal part is a mass coin
  times a phase:** `p̄·C = massCoin |p|² r` for an integer `r`. The coin is forced up to an overall phase (a vector
  phase, which no label reads) and one integer ratio, the mass angle `tan μ = r/|p|²`. The angle is the one unforced
  bit.
* `massCoin_mat`, `mat_diagonal`: read the other way, as a tessarine acting on the pair of movers, the mass coin is
  the tessarine `n + m·k` and the split shift, which treats the movers differently, is no tessarine. Either way the
  step needs one thing beyond translations and multiplication: in the chiral reading the flip is the mass, in this
  one it is the motion.

And how this sits with the sketch's chirality, whose second half is the right half conjugated, `χ = ψ̄_R`
(`Particles.lean`, §3c of `docs/particles.md`).

* `sketch_not_linear`: in those variables the Dirac mass is not linear over `ℤ[i]`, so it is no mixing `[ψ χ]·W`.
  `charge_forbids_mixing` speaks only of those, and does not reach it.
* `sketch_charge`: it still commutes with every charge phase `(u, ū)`: it is a Dirac mass, not a Majorana one.
* `sketch_rest`: on a particle at rest, `χ = ψ̄`, it is the vector phase `(u, ū)`, `u = n + im`: §3c's clock.
-/

open Matrix

namespace AlgebraicPhysics.TessWalk

open Motion Spinor Reading DiracWalk

/-! ## Reading the halves -/

theorem rp (x : Tess) : readPlus x = x.u + x.v := rfl
theorem rm (x : Tess) : readMinus x = x.u - x.v := rfl

/-- A tessarine is fixed by its two halves. -/
theorem ext_halves {x y : Tess} (hp : readPlus x = readPlus y) (hm : readMinus x = readMinus y) : x = y :=
  split_inj hp hm

/-- The embedding of `ℤ[i]` into the tessarines, `u ↦ u + 0·j`. -/
def U (u : GaussianInt) : Tess := ⟨u, 0⟩

theorem rp_U (u : GaussianInt) : readPlus (U u) = u := by rw [rp]; simp [U]
theorem rm_U (u : GaussianInt) : readMinus (U u) = u := by rw [rm]; simp [U]
theorem rp_j : readPlus Tess.j = 1 := by rw [rp]; simp [Tess.j]
theorem rm_j : readMinus Tess.j = -1 := by rw [rm]; simp [Tess.j]

/-! ## The flip `j ↦ −j` -/

/-- **The flip** `u + v·j ↦ u − v·j`. -/
def jflip (x : Tess) : Tess := ⟨x.u, -x.v⟩

theorem plus_jflip (x : Tess) : readPlus (jflip x) = readMinus x := by rw [rp, rm]; simp [jflip]; ring
theorem minus_jflip (x : Tess) : readMinus (jflip x) = readPlus x := by rw [rp, rm]; simp [jflip]

/-- **The flip is a ring automorphism**: on the halves it is the swap. -/
def jflipHom : Tess →+* Tess where
  toFun := jflip
  map_one' := ext_halves (by rw [plus_jflip, map_one, map_one]) (by rw [minus_jflip, map_one, map_one])
  map_mul' x y := ext_halves (by rw [plus_jflip, map_mul, map_mul, plus_jflip, plus_jflip])
    (by rw [minus_jflip, map_mul, map_mul, minus_jflip, minus_jflip])
  map_zero' := ext_halves (by rw [plus_jflip, map_zero, map_zero]) (by rw [minus_jflip, map_zero, map_zero])
  map_add' x y := ext_halves (by rw [plus_jflip, map_add, map_add, plus_jflip, plus_jflip])
    (by rw [minus_jflip, map_add, map_add, minus_jflip, minus_jflip])

theorem jflip_i : jflip Tess.i = Tess.i := by
  apply ext_halves <;> simp [rp, rm, jflip, Tess.i]

/-! ## The coin -/

/-- `i·m` as a tessarine. -/
def im (m : ℤ) : Tess := U ⟨0, m⟩

/-- **The mass coin in the tessarines**: `x ↦ n·x + i·m·jflip x`. -/
def coinT (n m : ℤ) (x : Tess) : Tess := (n : Tess) * x + im m * jflip x

theorem coinT_halves (n m : ℤ) (x : Tess) :
    readPlus (coinT n m x) = (n : GaussianInt) * readPlus x + ⟨0, m⟩ * readMinus x ∧
      readMinus (coinT n m x) = ⟨0, m⟩ * readPlus x + (n : GaussianInt) * readMinus x := by
  constructor
  · rw [coinT, map_add, map_mul, map_mul, map_intCast, plus_jflip, im, rp_U]
  · rw [coinT, map_add, map_mul, map_mul, map_intCast, minus_jflip, im, rm_U]; ring

/-- The halves of a tessarine, as the walk's pair (left-mover, right-mover). -/
def pair (x : Tess) : Fin 2 → GaussianInt := ![readPlus x, readMinus x]

/-- **On the halves, the coin is rung 0's mass coin.** -/
theorem coinT_massCoin (n m : ℤ) (x : Tess) : pair (coinT n m x) = massCoin n m *ᵥ pair x := by
  obtain ⟨h0, h1⟩ := coinT_halves n m x
  funext a
  fin_cases a
  · simp [pair, h0, massCoin, coin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pair, h1, massCoin, coin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **No tessarine multiplies as the mass does**: multiplication never mixes the halves. -/
theorem no_mult_mass (n m : ℤ) (hm : m ≠ 0) (t : Tess) : ∃ x, t * x ≠ coinT n m x := by
  refine ⟨1 + Tess.j, fun h => ?_⟩
  have e := congrArg readMinus h
  rw [map_mul, map_add, map_one, rm_j, (coinT_halves n m _).2, map_add, map_add, map_one, map_one, rp_j, rm_j]
    at e
  have : (⟨0, 2 * m⟩ : GaussianInt) = 0 := by
    have e' : (0 : GaussianInt) = ⟨0, m⟩ * 2 := by simpa using e
    rw [e']; ext <;> simp; ring
  have := congrArg Zsqrtd.im this
  simp at this
  exact hm this

/-- **The coin keeps the charge**: it commutes with the phase `i`. -/
theorem coinT_charge (n m : ℤ) (x : Tess) : coinT n m (Tess.i * x) = Tess.i * coinT n m x := by
  have hf : jflip (Tess.i * x) = Tess.i * jflip x := by
    have := jflipHom.map_mul Tess.i x
    simpa [jflipHom, jflip_i] using this
  rw [coinT, coinT, hf]; ring

/-! ## The walk -/

variable {N : ℕ}

/-- **The walk in the tessarines**: the coin, then the halves sent apart by the zero divisors `1 ± j`. -/
def tstep (n m : ℤ) (ψ : ZMod N → Tess) (x : ZMod N) : Tess :=
  (1 + Tess.j) * coinT n m (ψ (x + 1)) + (1 - Tess.j) * coinT n m (ψ (x - 1))

/-- **It is rung 0's walk on the halves**, at twice the scale. -/
theorem step_eq (n m : ℤ) (ψ : ZMod N → Tess) :
    (fun x => pair (tstep n m ψ x)) = fun x => (2 : GaussianInt) • step (n : GaussianInt) ⟨0, m⟩ (fun y => pair (ψ y)) x := by
  funext x a
  fin_cases a
  · have e := congrFun (coinT_massCoin n m (ψ (x + 1))) 0
    have h : readPlus (tstep n m ψ x) = 2 * readPlus (coinT n m (ψ (x + 1))) := by
      simp only [tstep, map_add, map_mul, map_sub, map_one, rp_j]; ring
    show readPlus (tstep n m ψ x) = 2 * (coin (n : GaussianInt) ⟨0, m⟩ *ᵥ pair (ψ (x + 1))) 0
    rw [h]; exact congrArg (fun t => 2 * t) e
  · have e := congrFun (coinT_massCoin n m (ψ (x - 1))) 1
    have h : readMinus (tstep n m ψ x) = 2 * readMinus (coinT n m (ψ (x - 1))) := by
      simp only [tstep, map_add, map_mul, map_sub, map_one, rm_j]; ring
    show readMinus (tstep n m ψ x) = 2 * (coin (n : GaussianInt) ⟨0, m⟩ *ᵥ pair (ψ (x - 1))) 1
    rw [h]; exact congrArg (fun t => 2 * t) e

/-! ## What is forced -/

/-- The squares of `1` among the tessarines are `±1` and `±j`. -/
theorem sq_eq_one {x : Tess} (h : x * x = 1) : x = 1 ∨ x = -1 ∨ x = Tess.j ∨ x = -Tess.j := by
  have hp : readPlus x * readPlus x = 1 := by rw [← map_mul, h, map_one]
  have hm : readMinus x * readMinus x = 1 := by rw [← map_mul, h, map_one]
  rcases mul_self_eq_one_iff.mp hp with hp | hp <;> rcases mul_self_eq_one_iff.mp hm with hm | hm
  · left; exact ext_halves (by rw [hp, map_one]) (by rw [hm, map_one])
  · right; right; left; exact ext_halves (by rw [hp, rp_j]) (by rw [hm, rm_j])
  · right; right; right; exact ext_halves (by rw [hp, map_neg, rp_j]) (by rw [hm, map_neg, rm_j, neg_neg])
  · right; left; exact ext_halves (by rw [hp, map_neg, map_one]) (by rw [hm, map_neg, map_one])

theorem U_eq (u : GaussianInt) : U u = ((u.re : ℤ) : Tess) + ((u.im : ℤ) : Tess) * Tess.i := by
  apply ext_halves
  · rw [rp_U, map_add, map_mul, map_intCast, map_intCast, rp]; ext <;> simp [Tess.i, gi]
  · rw [rm_U, map_add, map_mul, map_intCast, map_intCast, rm]; ext <;> simp [Tess.i, gi]

theorem decomp (x : Tess) : x = U x.u + U x.v * Tess.j := by
  apply ext_halves
  · rw [map_add, map_mul, rp_U, rp_U, rp_j, rp]; ring
  · rw [map_add, map_mul, rm_U, rm_U, rm_j, rm]; ring

/-- **The automorphisms that fix the charge phase `i` are the identity and the flip.** -/
theorem aut_fix_i (f : Tess ≃+* Tess) (hi : f Tess.i = Tess.i) : (∀ x, f x = x) ∨ (∀ x, f x = jflip x) := by
  have hU : ∀ u, f (U u) = U u := fun u => by
    rw [U_eq, map_add, map_mul, map_intCast, map_intCast, hi]
  have hj : f Tess.j * f Tess.j = 1 := by
    rw [← map_mul]
    have : Tess.j * Tess.j = 1 := ext_halves (by rw [map_mul, rp_j, map_one]; ring) (by rw [map_mul, rm_j, map_one]; ring)
    rw [this, map_one]
  have hj1 : Tess.j ≠ 1 := fun h => by have := congrArg readMinus h; rw [rm_j, map_one] at this; revert this; decide
  have hj2 : Tess.j ≠ -1 := fun h => by have := congrArg readPlus h; rw [rp_j, map_neg, map_one] at this; revert this; decide
  rcases sq_eq_one hj with h | h | h | h
  · exact absurd (f.injective (h.trans (map_one f).symm)) hj1
  · exact absurd (f.injective (h.trans (by rw [map_neg, map_one]))) hj2
  · left; intro x
    conv_lhs => rw [decomp x]
    rw [map_add, map_mul, hU, hU, h, ← decomp]
  · right; intro x
    conv_lhs => rw [decomp x]
    rw [map_add, map_mul, hU, hU, h]
    apply ext_halves
    · rw [plus_jflip, map_add, map_mul, map_neg, rp_U, rp_U, rp_j, rm]; ring
    · rw [minus_jflip, map_add, map_mul, map_neg, rm_U, rm_U, rm_j, rp]; ring

/-- **The coin is forced up to a phase and one ratio**: a parity-symmetric coin `[p, q; q, p]` whose `C·C†` has no
off-diagonal part is, times `p̄`, the mass coin of `|p|²` and an integer `r`. -/
theorem coin_forced (p q : GaussianInt) (h : (coin p q * (coin p q)ᴴ) 0 1 = 0) :
    ∃ r : ℤ, star p • coin p q = massCoin p.norm r := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h' : (⟨a, b⟩ : GaussianInt) * star ⟨c, d⟩ + ⟨c, d⟩ * star ⟨a, b⟩ = 0 := by
    simpa [coin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
  have hre : a * c + b * d = 0 := by
    have := congrArg Zsqrtd.re h'
    simp [Zsqrtd.star_mk] at this
    linarith
  refine ⟨a * d - b * c, ?_⟩
  refine Matrix.ext fun i k => ?_
  fin_cases i <;> fin_cases k <;>
    simp [coin, massCoin, Zsqrtd.star_mk, Zsqrtd.norm] <;> ext <;> simp <;> nlinarith [hre]

/-! ## The sketch's chirality: the second half conjugated -/

/-- The Dirac mass coin in the sketch's variables `(ψ_L, χ = ψ̄_R)`. -/
def sketchCoin (n m : ℤ) (ψ χ : GaussianInt) : GaussianInt × GaussianInt :=
  ((n : GaussianInt) * ψ + ⟨0, m⟩ * star χ, (n : GaussianInt) * χ - ⟨0, m⟩ * star ψ)

/-- It is the Dirac coin, carried over by `χ = ψ̄_R`. -/
theorem sketchCoin_dirac (n m : ℤ) (ψL ψR : GaussianInt) :
    sketchCoin n m ψL (star ψR) =
      ((massCoin n m *ᵥ ![ψL, ψR]) 0, star ((massCoin n m *ᵥ ![ψL, ψR]) 1)) := by
  refine Prod.ext ?_ ?_
  · simp [sketchCoin, massCoin, coin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [sketchCoin, massCoin, coin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']
    ext <;> simp <;> ring

/-- **It is not linear over `ℤ[i]`**, so it is no mixing `[ψ χ]·W`. -/
theorem sketch_not_linear (n m : ℤ) (hm : m ≠ 0) :
    (sketchCoin n m 0 gi).1 ≠ gi * (sketchCoin n m 0 1).1 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [sketchCoin, gi] at this
  exact hm (by linarith)

/-- **It keeps every charge** `(u, ū)`: a Dirac mass, not a Majorana one. -/
theorem sketch_charge (n m : ℤ) (u ψ χ : GaussianInt) :
    sketchCoin n m (u * ψ) (star u * χ) = (u * (sketchCoin n m ψ χ).1, star u * (sketchCoin n m ψ χ).2) := by
  simp only [sketchCoin, star_mul', star_star, Prod.mk.injEq]
  constructor <;> ring

/-- **On a particle at rest it is the vector phase** `(u, ū)`, `u = n + i·m`: §3c's clock. -/
theorem sketch_rest (n m : ℤ) (v : GaussianInt) :
    sketchCoin n m v (star v) = ((⟨n, m⟩ : GaussianInt) * v, star ((⟨n, m⟩ : GaussianInt) * v)) := by
  simp only [sketchCoin, star_star, star_mul', Prod.mk.injEq]
  have e1 : (⟨n, m⟩ : GaussianInt) = (n : GaussianInt) + ⟨0, m⟩ := by ext <;> simp
  rw [e1]
  refine ⟨by ring, ?_⟩
  have e3 : star ((n : GaussianInt) + ⟨0, m⟩) = (n : GaussianInt) - ⟨0, m⟩ := by ext <;> simp [Zsqrtd.star_mk]
  rw [e3]; ring

/-! ## The other reading: mass as a tessarine, motion as the flip

Read instead as a tessarine acting on the pair of movers (`Tess.mat`, Stage 1 of `docs/tessarines.md`), the roles trade.
-/

/-- **In the rest-frame reading the mass coin is a tessarine**, `n + m·k`. -/
theorem massCoin_mat (n m : ℤ) : massCoin n m = Tess.mat ⟨n, ⟨0, m⟩⟩ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> rfl

/-- **And the movers' split is no tessarine**: a tessarine that acts diagonally on the movers acts the same on both. -/
theorem mat_diagonal (x : Tess) (h : Tess.mat x 0 1 = 0) : Tess.mat x = x.u • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  have hv : x.v = 0 := h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [Tess.mat, hv]

end AlgebraicPhysics.TessWalk
