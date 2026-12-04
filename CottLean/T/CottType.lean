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
reversibility field is `T.Norm`'s `*_recoverable_iff_norm`. So the residue is where the loss is, and it is
kept, not divided away. Under plain injectivity `⊗`, `+` and `*` would not be reversible at all (`T.Recovery`).

## The instances

All four live on the one carrier `T`, as four types, each with its own pair of operations: `T.Types.C`,
`T.Types.SD`, `T.Types.Q` and `T.Types.Par`.

| type | add-like | unit | inverse | residue | mul-like | unit | reciprocal | residue |
|---|---|---|---|---|---|---|---|---|
| `C` | `⊕` | `0ω` | `T(−p,−q)` | `1` | `⊗` | `T(0,1)` | `T(−p,q)` | `p² + q²` |
| `SD` | `⊕` | `0ω` | `T(−p,−q)` | `1` | `⊚` | `T(0,1)` | `T(−p,q)` | `q² − p²` |
| `Q` | `+` | `T(0,1)` | `T(−p,q)` | `q²` | `*` | `T(1,1)` | `T(q,p)` | `p·q` |
| `Par` | `∥` | `ω` | `T(p,−q)` | `p²` | `*` | `T(1,1)` | `T(q,p)` | `p·q` |

The residue is the determinant of the linear map `x ↦ op x k`, so the rows of `C` and `SD` show the
elliptic and hyperbolic rings, and `Q`'s `+` the parabolic one (`q²`, a square: the dual numbers).

## Algebraic form

How a type relates to another is a `Hom`: a map carrying both operations. `reciprocal` is one from `Q`
onto `Par` (`Q_to_Par`).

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

namespace T.Types

/-- `⊕` forgets nothing, against any `k`. -/
private theorem oplus_reversible (k : T) : Cott.Recoverable oplus k ↔ (1 : ℤ) ≠ 0 :=
  ⟨fun _ => one_ne_zero, fun _ => oplus_recoverable k⟩

/-! ## The instances -/

/-- `C`: `⊕` and `⊗`, the Gaussian integers. -/
def C : CottType T where
  add := oplus
  mul := otimes
  zero := «0ω»
  one := ⟨0, 1⟩
  inv := oplusInverse
  recip := fun a => ⟨-a.p, a.q⟩
  scale := scale
  addResidue := fun _ => 1
  mulResidue := fun a => a.p ^ 2 + a.q ^ 2
  add_comm := fun a b => by ext <;> simp [oplus] <;> ring
  mul_comm := fun a b => by ext <;> simp [otimes] <;> ring
  add_zero := fun a => by ext <;> simp [oplus, «0ω»]
  mul_one := fun a => by ext <;> simp [otimes]
  add_inv := fun a => by ext <;> simp [oplus, oplusInverse, scale, «0ω»]
  mul_recip := fun a => by ext <;> simp [otimes, scale]; ring
  add_reversible := oplus_reversible
  mul_reversible := otimes_recoverable_iff_norm

/-- `SD`: `⊕` and `⊚`, the split-complex integers, `ℤ × ℤ` in the coordinates `(S, D)`. -/
def SD : CottType T where
  add := oplus
  mul := splitTimes
  zero := «0ω»
  one := ⟨0, 1⟩
  inv := oplusInverse
  recip := fun a => ⟨-a.p, a.q⟩
  scale := scale
  addResidue := fun _ => 1
  mulResidue := fun a => a.q ^ 2 - a.p ^ 2
  add_comm := C.add_comm
  mul_comm := fun a b => by ext <;> simp [splitTimes, qtimes] <;> ring
  add_zero := C.add_zero
  mul_one := fun a => by ext <;> simp [splitTimes, qtimes]
  add_inv := C.add_inv
  mul_recip := fun a => by ext <;> simp [splitTimes, qtimes, scale]; ring
  add_reversible := oplus_reversible
  mul_reversible := splitTimes_recoverable_iff_norm

/-- `Q`: fraction `+` and `*`, the wheel. Its `+` is the dual-number product. -/
def Q : CottType T where
  add := (· + ·)
  mul := (· * ·)
  zero := ⟨0, 1⟩
  one := ⟨1, 1⟩
  inv := fun a => -a
  recip := reciprocal
  scale := scale
  addResidue := fun a => a.q ^ 2
  mulResidue := fun a => a.p * a.q
  add_comm := fun a b => by ext <;> simp <;> ring
  mul_comm := fun a b => by ext <;> simp <;> ring
  add_zero := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  add_inv := fun a => by ext <;> simp [scale]; ring
  mul_recip := fun a => by ext <;> simp [reciprocal, scale]; ring
  add_reversible := plus_recoverable_iff_norm
  mul_reversible := times_recoverable_iff_norm

/-- `Par`: the parallel sum `∥` and `*`. `Q` read through the reciprocal. -/
def Par : CottType T where
  add := par
  mul := (· * ·)
  zero := «ω»
  one := ⟨1, 1⟩
  inv := fun a => ⟨a.p, -a.q⟩
  recip := reciprocal
  scale := scale
  addResidue := fun a => a.p ^ 2
  mulResidue := fun a => a.p * a.q
  add_comm := par_comm
  mul_comm := Q.mul_comm
  add_zero := par_omega
  mul_one := Q.mul_one
  add_inv := fun a => by ext <;> simp [par, scale, «ω»]; ring
  mul_recip := Q.mul_recip
  add_reversible := par_recoverable_iff_norm
  mul_reversible := times_recoverable_iff_norm

/-- The reciprocal relates `Q`'s algebraic form to `Par`'s: it carries `+` to `∥` and `*` to `*`. -/
def Q_to_Par : CottType.Hom Q Par where
  toFun := reciprocal
  map_add := fun a b => by
    change reciprocal (a + b) = reciprocal a ∥ reciprocal b
    ext <;> simp [par, reciprocal]; ring
  map_mul := fun a b => by
    change reciprocal (a * b) = reciprocal a * reciprocal b
    ext <;> simp [reciprocal]

end T.Types
