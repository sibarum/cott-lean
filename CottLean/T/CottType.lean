import CottLean.T.Norm

/-!
# A COTT type

A draft of the reformulation: a COTT type is a carrier with a commutative add-like operation and a
commutative mul-like operation, each total, each with a unit and an undo (the inverse for the add-like
one, the reciprocal for the mul-like one), and each reversible.

**Reversible means reversible with its residual.** Nothing is quotiented, so an undo does not return the
unit itself. It returns the unit scaled by one integer, the residue, which is the determinant of the
operation by that operand:

```
add a (inv a)   = addResidue a · zero
mul a (recip a) = mulResidue a · one
```

and the operation forgets nothing against `k` exactly when `k`'s residue is not zero (`add_reversible`,
`mul_reversible`). Every residue below is the norm of the operation's quadratic ring, and each
reversibility field is `T.Norm`'s `*_recoverable_iff_norm`, read through the type's encoding. So the
residue is where the loss is, and it is kept, not divided away. Under plain injectivity `⊗`, `+` and `*` would not be reversible at all (`T.Recovery`).

## The instances

Each type is its own carrier, with its own coordinates, its own `add` and `mul`, and its own named
elements: `Cott.C`, `Cott.SD`, `Cott.Q` and `Cott.Par`. No element of one is an element of another, so
one type's operation cannot be applied to another's values: `C.i` and `Q.ω` cannot be multiplied.

| type | element | add | unit | inverse | residue | mul | unit | undo | residue |
|---|---|---|---|---|---|---|---|---|---|
| `C` | `re + im·i` | coordinatewise | `0` | `−x` | `1` | `i² = −1` | `1` | conjugate | `re² + im²` |
| `SD` | `re + hy·j` | coordinatewise | `0` | `−x` | `1` | `j² = 1` | `1` | conjugate | `re² − hy²` |
| `Q` | `num ÷ den` | cross-multiply | `0 ÷ 1` | `−num ÷ den` | `den²` | coordinatewise | `1 ÷ 1` | `den ÷ num` | `num·den` |
| `Par` | `num ÷ den` | parallel sum | `1 ÷ 0` | `num ÷ −den` | `num²` | coordinatewise | `1 ÷ 1` | `den ÷ num` | `num·den` |

The residue is the determinant of the linear map `x ↦ op x k`, so the rows of `C` and `SD` show the
elliptic and hyperbolic rings, and `Q`'s `add` the parabolic one (`den²`, a square: the dual numbers).

## Algebraic form

How a type relates to another is a `Hom`: a map carrying both operations. The reciprocal is one from `Q`
onto `Par` (`Q_to_Par`).

Each type also has `toT`, its encoding in the shared pair `T` that the older files are written on. It
carries the type's operations to `T`'s (`C.toT_mul`: `C`'s `mul` is `⊗`), which is how the reversibility
fields reuse `T.Norm`. It is an encoding, not a `Hom` between types: two types encoded at the same `T`
are not thereby related.

## Not here

* `P` and `L` are not types at the flat level: `P` has no homogeneous addition (`no_homogeneous_P_add`),
  and `L` has no flat product. Their pairs live one level up, nested.
* `Z`, `X`, `E` and `B` are not instances yet.
* Associativity, distributivity and laws for `scale` are not asked for. The residual `+` of `T.Residual`
  is not associative, so asking for associativity would exclude it.
-/

/-- Knowing `k`, the operand `a` can be read back from `op a k`. -/
def Cott.Recoverable {V : Type*} (op : V → V → V) (k : V) : Prop :=
  ∀ a a', op a k = op a' k → a = a'

/-- A COTT type: two commutative total operations, each with a unit and an undo that returns the unit up
to an integer residue, and each reversible exactly where that residue is not zero. -/
structure CottType (V : Type*) where
  /-- The add-like operation. -/
  add : V → V → V
  /-- The mul-like operation. -/
  mul : V → V → V
  /-- The unit of `add`. -/
  zero : V
  /-- The unit of `mul`. -/
  one : V
  /-- The undo of `add`: the inverse. -/
  inv : V → V
  /-- The undo of `mul`: the reciprocal. -/
  recip : V → V
  /-- Integer scaling, in which a residue is kept. -/
  scale : ℤ → V → V
  /-- What `add a (inv a)` keeps of `a`. -/
  addResidue : V → ℤ
  /-- What `mul a (recip a)` keeps of `a`. -/
  mulResidue : V → ℤ
  add_comm : ∀ a b, add a b = add b a
  mul_comm : ∀ a b, mul a b = mul b a
  add_zero : ∀ a, add a zero = a
  mul_one : ∀ a, mul a one = a
  add_inv : ∀ a, add a (inv a) = scale (addResidue a) zero
  mul_recip : ∀ a, mul a (recip a) = scale (mulResidue a) one
  add_reversible : ∀ k, Cott.Recoverable add k ↔ addResidue k ≠ 0
  mul_reversible : ∀ k, Cott.Recoverable mul k ↔ mulResidue k ≠ 0

namespace CottType

/-- A map between two COTT types that carries both operations: how one type's algebraic form relates to
another's. -/
structure Hom {V W : Type*} (A : CottType V) (B : CottType W) where
  toFun : V → W
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

end CottType

namespace Cott

/-- Reversibility read through a bijection that carries the operation: `k` forgets nothing under `op`
exactly when its image forgets nothing under `op'`. -/
theorem recoverable_equiv {V W : Type*} (e : V ≃ W) {op : V → V → V} {op' : W → W → W}
    (h : ∀ a b, e (op a b) = op' (e a) (e b)) (k : V) :
    Recoverable op k ↔ Recoverable op' (e k) := by
  constructor
  · intro hk a' b' hab
    obtain ⟨a, rfl⟩ := e.surjective a'
    obtain ⟨b, rfl⟩ := e.surjective b'
    rw [← h, ← h] at hab
    exact congrArg e (hk a b (e.injective hab))
  · intro hk a b hab
    apply e.injective
    apply hk
    rw [← h, ← h, hab]

/-! ## `C`: the Gaussian integers -/

/-- An element of `C`: the Gaussian integer `re + im·i`. -/
@[ext]
structure C where
  /-- The real part. -/
  re : ℤ
  /-- The imaginary part. -/
  im : ℤ
  deriving DecidableEq, Repr

namespace C

/-- `C`'s addition, coordinate by coordinate. -/
def add (x y : C) : C := ⟨x.re + y.re, x.im + y.im⟩
/-- `C`'s multiplication, with `i² = −1`. -/
def mul (x y : C) : C := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
/-- The unit of `add`. -/
def zero : C := ⟨0, 0⟩
/-- The unit of `mul`. -/
def one : C := ⟨1, 0⟩
/-- `i`. -/
def i : C := ⟨0, 1⟩
/-- The inverse of `add`. -/
def neg (x : C) : C := ⟨-x.re, -x.im⟩
/-- The undo of `mul`: the conjugate. -/
def conj (x : C) : C := ⟨x.re, -x.im⟩
/-- Integer scaling. -/
def scale (k : ℤ) (x : C) : C := ⟨k * x.re, k * x.im⟩
/-- The norm `re² + im²`: what `mul x (conj x)` keeps of `x`. -/
def norm (x : C) : ℤ := x.re ^ 2 + x.im ^ 2

/-- `i² = −1`, in `C`, with norm `1` throughout. -/
theorem i_mul_i : mul i i = neg one := by decide

/-- The encoding in the shared pair `T` that the older files use: `re + im·i` is `T(im, re)`. An
encoding, not a `Hom`: it says where `C`'s elements sit in `T`, not that `T` means them. -/
def toT : C ≃ T where
  toFun x := ⟨x.im, x.re⟩
  invFun t := ⟨t.q, t.p⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toT_add (x y : C) : toT (add x y) = T.oplus (toT x) (toT y) :=
  rfl

theorem toT_mul (x y : C) : toT (mul x y) = T.otimes (toT x) (toT y) := by
  ext <;> simp only [toT, mul, T.otimes, Equiv.coe_fn_mk]
  ring

/-- `C` as a COTT type. -/
def type : CottType C where
  add := add
  mul := mul
  zero := zero
  one := one
  inv := neg
  recip := conj
  scale := scale
  addResidue := fun _ => 1
  mulResidue := norm
  add_comm := fun a b => by ext <;> simp only [add] <;> ring
  mul_comm := fun a b => by ext <;> simp only [mul] <;> ring
  add_zero := fun a => by ext <;> simp [add, zero]
  mul_one := fun a => by ext <;> simp [mul, one]
  add_inv := fun a => by ext <;> simp [add, neg, scale, zero]
  mul_recip := fun a => by ext <;> simp only [mul, conj, scale, one, norm] <;> ring
  add_reversible := fun k =>
    ⟨fun _ => one_ne_zero, fun _ => (recoverable_equiv toT toT_add k).2 (T.oplus_recoverable _)⟩
  mul_reversible := fun k => (recoverable_equiv toT toT_mul k).trans <|
    (T.otimes_recoverable_iff_norm _).trans <| by simp [toT, norm, add_comm]

end C

/-! ## `SD`: the split-complex integers -/

/-- An element of `SD`: the split-complex integer `re + hy·j`, with `j² = 1`. -/
@[ext]
structure SD where
  /-- The real part. -/
  re : ℤ
  /-- The hyperbolic part, the coefficient of `j`. -/
  hy : ℤ
  deriving DecidableEq, Repr

namespace SD

/-- `SD`'s addition, coordinate by coordinate. -/
def add (x y : SD) : SD := ⟨x.re + y.re, x.hy + y.hy⟩
/-- `SD`'s multiplication, with `j² = 1`. -/
def mul (x y : SD) : SD := ⟨x.re * y.re + x.hy * y.hy, x.re * y.hy + x.hy * y.re⟩
/-- The unit of `add`. -/
def zero : SD := ⟨0, 0⟩
/-- The unit of `mul`. -/
def one : SD := ⟨1, 0⟩
/-- `j`. -/
def j : SD := ⟨0, 1⟩
/-- The inverse of `add`. -/
def neg (x : SD) : SD := ⟨-x.re, -x.hy⟩
/-- The undo of `mul`: the conjugate. -/
def conj (x : SD) : SD := ⟨x.re, -x.hy⟩
/-- Integer scaling. -/
def scale (k : ℤ) (x : SD) : SD := ⟨k * x.re, k * x.hy⟩
/-- The norm `re² − hy²`: what `mul x (conj x)` keeps of `x`. -/
def norm (x : SD) : ℤ := x.re ^ 2 - x.hy ^ 2

/-- `j² = 1`, in `SD`. -/
theorem j_mul_j : mul j j = one := by decide

/-- The encoding in the shared pair `T`: `re + hy·j` is `T(hy, re)`. -/
def toT : SD ≃ T where
  toFun x := ⟨x.hy, x.re⟩
  invFun t := ⟨t.q, t.p⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toT_add (x y : SD) : toT (add x y) = T.oplus (toT x) (toT y) :=
  rfl

theorem toT_mul (x y : SD) : toT (mul x y) = T.splitTimes (toT x) (toT y) := by
  ext <;> simp only [toT, mul, T.splitTimes, T.qtimes, Equiv.coe_fn_mk] <;> ring

/-- `SD` as a COTT type. -/
def type : CottType SD where
  add := add
  mul := mul
  zero := zero
  one := one
  inv := neg
  recip := conj
  scale := scale
  addResidue := fun _ => 1
  mulResidue := norm
  add_comm := fun a b => by ext <;> simp only [add] <;> ring
  mul_comm := fun a b => by ext <;> simp only [mul] <;> ring
  add_zero := fun a => by ext <;> simp [add, zero]
  mul_one := fun a => by ext <;> simp [mul, one]
  add_inv := fun a => by ext <;> simp [add, neg, scale, zero]
  mul_recip := fun a => by ext <;> simp only [mul, conj, scale, one, norm] <;> ring
  add_reversible := fun k =>
    ⟨fun _ => one_ne_zero, fun _ => (recoverable_equiv toT toT_add k).2 (T.oplus_recoverable _)⟩
  mul_reversible := fun k => (recoverable_equiv toT toT_mul k).trans <|
    (T.splitTimes_recoverable_iff_norm _).trans <| by simp [toT, norm]

end SD

/-! ## `Q`: fractions -/

/-- An element of `Q`: the fraction `num ÷ den`, unevaluated. `den` may be zero. -/
@[ext]
structure Q where
  /-- The numerator. -/
  num : ℤ
  /-- The denominator. -/
  den : ℤ
  deriving DecidableEq, Repr

namespace Q

/-- `Q`'s addition: cross-multiply, always. -/
def add (x y : Q) : Q := ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
/-- `Q`'s multiplication, numerator by numerator and denominator by denominator. -/
def mul (x y : Q) : Q := ⟨x.num * y.num, x.den * y.den⟩
/-- The unit of `add`, `0 ÷ 1`. -/
def zero : Q := ⟨0, 1⟩
/-- The unit of `mul`, `1 ÷ 1`. -/
def one : Q := ⟨1, 1⟩
/-- `1 ÷ 0`. -/
def ω : Q := ⟨1, 0⟩
/-- The inverse of `add`. -/
def neg (x : Q) : Q := ⟨-x.num, x.den⟩
/-- The undo of `mul`: the reciprocal. Total: `zero` and `ω` are each other's. -/
def recip (x : Q) : Q := ⟨x.den, x.num⟩
/-- Integer scaling: the same fraction, written `k` times larger. -/
def scale (k : ℤ) (x : Q) : Q := ⟨k * x.num, k * x.den⟩

/-- The encoding in the shared pair `T`: `num ÷ den` is `T(num, den)`. -/
def toT : Q ≃ T where
  toFun x := ⟨x.num, x.den⟩
  invFun t := ⟨t.p, t.q⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toT_add (x y : Q) : toT (add x y) = toT x + toT y := rfl

theorem toT_mul (x y : Q) : toT (mul x y) = toT x * toT y := rfl

/-- `Q` as a COTT type. Its `add` is the dual-number product, so its residue is a square. -/
def type : CottType Q where
  add := add
  mul := mul
  zero := zero
  one := one
  inv := neg
  recip := recip
  scale := scale
  addResidue := fun a => a.den ^ 2
  mulResidue := fun a => a.num * a.den
  add_comm := fun a b => by ext <;> simp only [add] <;> ring
  mul_comm := fun a b => by ext <;> simp only [mul] <;> ring
  add_zero := fun a => by ext <;> simp [add, zero]
  mul_one := fun a => by ext <;> simp [mul, one]
  add_inv := fun a => by ext <;> simp only [add, neg, scale, zero] <;> ring
  mul_recip := fun a => by ext <;> simp only [mul, recip, scale, one] <;> ring
  add_reversible := fun k => (recoverable_equiv toT toT_add k).trans (T.plus_recoverable_iff_norm _)
  mul_reversible := fun k => (recoverable_equiv toT toT_mul k).trans (T.times_recoverable_iff_norm _)

end Q

/-! ## `Par`: fractions under the parallel sum -/

/-- An element of `Par`: the fraction `num ÷ den`, added as resistances in parallel. -/
@[ext]
structure Par where
  /-- The numerator. -/
  num : ℤ
  /-- The denominator. -/
  den : ℤ
  deriving DecidableEq, Repr

namespace Par

/-- `Par`'s addition, the parallel sum: `x·y / (x + y)`. -/
def add (x y : Par) : Par := ⟨x.num * y.num, x.num * y.den + y.num * x.den⟩
/-- `Par`'s multiplication, numerator by numerator and denominator by denominator. -/
def mul (x y : Par) : Par := ⟨x.num * y.num, x.den * y.den⟩
/-- The unit of `add`, `1 ÷ 0`: an open circuit. -/
def zero : Par := ⟨1, 0⟩
/-- The unit of `mul`, `1 ÷ 1`. -/
def one : Par := ⟨1, 1⟩
/-- The inverse of `add`. -/
def neg (x : Par) : Par := ⟨x.num, -x.den⟩
/-- The undo of `mul`: the reciprocal. -/
def recip (x : Par) : Par := ⟨x.den, x.num⟩
/-- Integer scaling. -/
def scale (k : ℤ) (x : Par) : Par := ⟨k * x.num, k * x.den⟩

/-- The encoding in the shared pair `T`: `num ÷ den` is `T(num, den)`. -/
def toT : Par ≃ T where
  toFun x := ⟨x.num, x.den⟩
  invFun t := ⟨t.p, t.q⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toT_add (x y : Par) : toT (add x y) = T.par (toT x) (toT y) := rfl

theorem toT_mul (x y : Par) : toT (mul x y) = toT x * toT y := rfl

/-- `Par` as a COTT type. -/
def type : CottType Par where
  add := add
  mul := mul
  zero := zero
  one := one
  inv := neg
  recip := recip
  scale := scale
  addResidue := fun a => a.num ^ 2
  mulResidue := fun a => a.num * a.den
  add_comm := fun a b => by ext <;> simp only [add] <;> ring
  mul_comm := fun a b => by ext <;> simp only [mul] <;> ring
  add_zero := fun a => by ext <;> simp [add, zero]
  mul_one := fun a => by ext <;> simp [mul, one]
  add_inv := fun a => by ext <;> simp only [add, neg, scale, zero] <;> ring
  mul_recip := fun a => by ext <;> simp only [mul, recip, scale, one] <;> ring
  add_reversible := fun k => (recoverable_equiv toT toT_add k).trans (T.par_recoverable_iff_norm _)
  mul_reversible := fun k => (recoverable_equiv toT toT_mul k).trans (T.times_recoverable_iff_norm _)

end Par

/-! ## Between the types -/

/-- The reciprocal relates `Q`'s algebraic form to `Par`'s: it carries `Q`'s `add` to `Par`'s parallel
sum and `Q`'s `mul` to `Par`'s. -/
def Q_to_Par : CottType.Hom Q.type Par.type where
  toFun x := ⟨x.den, x.num⟩
  map_add := fun a b => by
    simp only [Q.type, Par.type]
    ext <;> simp only [Q.add, Par.add]
    ring
  map_mul := fun a b => by
    simp only [Q.type, Par.type]
    ext <;> simp only [Q.mul, Par.mul]

/-- `C`'s `i` squares to `C`'s `neg one` (`C.i_mul_i`). In `Q` nothing squares to `Q`'s `neg one`:
`num² = −1` has no integer solution. -/
theorem Q.no_i (x : Q) : Q.mul x x ≠ Q.neg Q.one := by
  intro h
  have := congrArg Q.num h
  simp [Q.mul, Q.neg, Q.one] at this
  nlinarith [sq_nonneg x.num]

end Cott
