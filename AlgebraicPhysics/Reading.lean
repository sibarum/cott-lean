import AlgebraicPhysics.Spinor

/-!
# The reading of one half is a ring map

The tessarines are chosen so that a measurement can be a quotient: a reading that keeps one half of a state and
hides the other. This file proves that the choice delivers it, and why the alternatives do not.

* `instCommRing`: the tessarines are a commutative ring, carried over from the pair of halves by the split, which
  loses nothing (`split_injective`).
* `readPlus`, `readMinus`: reading one half, `x ↦ x₊` or `x ↦ x₋`, is a ring map to the Gaussian integers.
* `readPlus_eq_zero_iff`: what the reading forgets is exactly the multiples of `1 − j`, the other half.
* `hidden_half`: nothing is lost in total: a tessarine both readings miss is zero. And `one_sub_j_hidden`: the
  hidden part is not empty: `1 − j` reads `0` on one half and `2` on the other.
* `zero_divisors`: `(1 + j)(1 − j) = 0`. The quotient needs them.
* `field_hides_nothing`: a field cannot hide anything: every reading of a field into a nonzero ring is injective.
  So ℂ alone, the algebra of totality, has no hidden quotient, and `j`, which brings the zero divisors, is what
  makes one possible.
* `reading_kills_commutators`: every reading into a commutative ring sends `ab − ba` to `0`. Non-commutativity in
  the numbers would be invisible to every reading.
* `anticommuting_unreadable`: worse, two units that anticommute, `ji = −ij`, as in the quaternions and the
  split-quaternions, force `2 = 0` in every commutative ring that reads them. Those algebras have no reading into
  ℂ or the Gaussian integers at all.
-/

namespace AlgebraicPhysics.Reading

open Motion Spinor

/-! ## The tessarines are a commutative ring -/

instance : Zero Tess := ⟨⟨0, 0⟩⟩
instance : One Tess := ⟨Tess.one⟩
instance : Add Tess := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Mul Tess := ⟨Tess.mul⟩
instance : Neg Tess := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub Tess := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : SMul ℕ Tess := ⟨fun n x => ⟨n • x.u, n • x.v⟩⟩
instance : SMul ℤ Tess := ⟨fun n x => ⟨n • x.u, n • x.v⟩⟩
instance : NatCast Tess := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Tess := ⟨fun n => ⟨n, 0⟩⟩

/-- Powers by repeated multiplication. -/
def tpow (x : Tess) : ℕ → Tess
  | 0 => 1
  | n + 1 => tpow x n * x

instance : Pow Tess ℕ := ⟨tpow⟩

/-- The split into halves, as one map to pairs. -/
def split (x : Tess) : GaussianInt × GaussianInt := (plus x, minus x)

theorem split_injective : Function.Injective split :=
  fun _ _ h => split_inj (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem split_mul (x y : Tess) : split (x * y) = split x * split y :=
  Prod.ext (plus_mul x y) (minus_mul x y)

/-- **The tessarines are a commutative ring**, the pair of halves' ring carried back by the split. -/
instance instCommRing : CommRing Tess :=
  Function.Injective.commRing split split_injective
    (Prod.ext (by change (0 : GaussianInt) + 0 = 0; ring) (by change (0 : GaussianInt) - 0 = 0; ring))
    (Prod.ext (by change (1 : GaussianInt) + 0 = 1; ring) (by change (1 : GaussianInt) - 0 = 1; ring))
    (fun x y => Prod.ext (by change (x.u + y.u) + (x.v + y.v) = (x.u + x.v) + (y.u + y.v); ring)
      (by change (x.u + y.u) - (x.v + y.v) = (x.u - x.v) + (y.u - y.v); ring))
    split_mul
    (fun x => Prod.ext (by change -x.u + -x.v = -(x.u + x.v); ring) (by change -x.u - -x.v = -(x.u - x.v); ring))
    (fun x y => Prod.ext (by change (x.u - y.u) + (x.v - y.v) = (x.u + x.v) - (y.u + y.v); ring)
      (by change (x.u - y.u) - (x.v - y.v) = (x.u - x.v) - (y.u - y.v); ring))
    (fun n x => Prod.ext (by change n • x.u + n • x.v = n • (x.u + x.v); rw [smul_add])
      (by change n • x.u - n • x.v = n • (x.u - x.v); rw [smul_sub]))
    (fun n x => Prod.ext (by change n • x.u + n • x.v = n • (x.u + x.v); rw [smul_add])
      (by change n • x.u - n • x.v = n • (x.u - x.v); rw [smul_sub]))
    (fun x n => by
      induction n with
      | zero => exact Prod.ext (by change (1 : GaussianInt) + 0 = 1; ring) (by change (1 : GaussianInt) - 0 = 1; ring)
      | succ n ih => rw [pow_succ, ← ih, ← split_mul]; rfl)
    (fun n => Prod.ext (by change (n : GaussianInt) + 0 = n; ring) (by change (n : GaussianInt) - 0 = n; ring))
    (fun n => Prod.ext (by change (n : GaussianInt) + 0 = n; ring) (by change (n : GaussianInt) - 0 = n; ring))

/-! ## Reading one half -/

/-- **Reading the `e₊` half is a ring map**: `x ↦ x₊`. -/
def readPlus : Tess →+* GaussianInt where
  toFun := plus
  map_one' := by change (1 : GaussianInt) + 0 = 1; ring
  map_mul' := plus_mul
  map_zero' := by change (0 : GaussianInt) + 0 = 0; ring
  map_add' x y := by change (x.u + y.u) + (x.v + y.v) = (x.u + x.v) + (y.u + y.v); ring

/-- **Reading the `e₋` half is a ring map**: `x ↦ x₋`. -/
def readMinus : Tess →+* GaussianInt where
  toFun := minus
  map_one' := by change (1 : GaussianInt) - 0 = 1; ring
  map_mul' := minus_mul
  map_zero' := by change (0 : GaussianInt) - 0 = 0; ring
  map_add' x y := by change (x.u + y.u) - (x.v + y.v) = (x.u - x.v) + (y.u - y.v); ring

/-- **The reading forgets exactly the other half**: the multiples of `1 − j`. -/
theorem readPlus_eq_zero_iff (x : Tess) : readPlus x = 0 ↔ ∃ a : Tess, x = a * (1 - Tess.j) := by
  constructor
  · intro h
    have hv : x.v = -x.u := by
      have : x.u + x.v = 0 := h
      linear_combination this
    refine ⟨⟨x.u, 0⟩, Tess.ext ?_ ?_⟩
    · change x.u = x.u * (1 - 0) + 0 * (0 - 1); ring
    · change x.v = x.u * (0 - 1) + 0 * (1 - 0); rw [hv]; ring
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_sub, map_one]
    have : readPlus Tess.j = 1 := by change (0 : GaussianInt) + 1 = 1; ring
    rw [this, sub_self, mul_zero]

/-- **Nothing is lost in total**: a tessarine both readings miss is zero. -/
theorem hidden_half (x : Tess) (hp : readPlus x = 0) (hm : readMinus x = 0) : x = 0 :=
  split_inj (hp.trans rfl) (hm.trans rfl)

/-- **The hidden part is not empty**: `1 − j` reads `0` on one half and `2` on the other. -/
theorem one_sub_j_hidden : readPlus (1 - Tess.j) = 0 ∧ readMinus (1 - Tess.j) = 2 := by
  constructor
  · change (1 - 0 : GaussianInt) + (0 - 1) = 0; ring
  · change (1 - 0 : GaussianInt) - (0 - 1) = 2; ring

/-- **The zero divisors**: `(1 + j)(1 − j) = 0`, both nonzero. -/
theorem zero_divisors : (1 + Tess.j) * (1 - Tess.j) = 0 ∧ 1 + Tess.j ≠ 0 ∧ 1 - Tess.j ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply split_injective
    rw [split_mul]
    exact Prod.ext (by decide) (by decide)
  · intro h
    have := congrArg readPlus h
    revert this; decide
  · intro h
    have := congrArg readMinus h
    revert this; decide

/-! ## Why `j`, and why commuting -/

/-- **A field hides nothing**: every reading of a field into a nonzero ring is injective. -/
theorem field_hides_nothing {K S : Type*} [Field K] [Semiring S] [Nontrivial S] (f : K →+* S) :
    Function.Injective f :=
  f.injective

/-- **A reading kills every commutator.** -/
theorem reading_kills_commutators {R S : Type*} [Ring R] [CommRing S] (f : R →+* S) (a b : R) :
    f (a * b - b * a) = 0 := by
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self]

/-- **Anticommuting units have no reading** except into a ring where `2 = 0`. -/
theorem anticommuting_unreadable {R S : Type*} [Ring R] [CommRing S] (f : R →+* S) (i j : R)
    (hi : IsUnit i) (hj : IsUnit j) (hanti : j * i = -(i * j)) : (2 : S) = 0 := by
  have hcomm : f (i * j) = f (j * i) := by rw [map_mul, map_mul, mul_comm]
  rw [hanti, map_neg] at hcomm
  have h2 : 2 * f (i * j) = 0 := by linear_combination hcomm
  have hu : IsUnit (f (i * j)) := (hi.mul hj).map f
  obtain ⟨u, hu⟩ := hu
  have := congrArg (· * (↑u⁻¹ : S)) h2
  simp only [← hu, mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
  exact this

end AlgebraicPhysics.Reading
