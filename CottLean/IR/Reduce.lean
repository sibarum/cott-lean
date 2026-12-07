import CottLean.IR.Dialect

/-!
# The reduced level: the ratio quotient, with its residue

`(2, 4)` and `(1, 2)` are different `Q` pairs with one ratio. Reducing divides out their common size,
`gcd(num, den)`, and keeps it: the reduced form is the pair's ray together with its size.

```
reduce (num ÷ den) = (ray, size)      size = gcd(num, den),  ray = (num / size) ÷ (den / size)
```

The sign is not a common factor here: `(−1, −2)` reduces to the ray `(−1, −2)` with size `1`, apart
from `(1, 2)`. Only positive scale is divided out.

## What is proved

* `lift_reduce`: nothing is lost. The ray scaled by its size is the pair again, for every pair, `0 ÷ 0`
  included.
* `coprime_reduce`: off `0 ÷ 0`, the ray is coprime.
* `reduce_scale`: scaling a pair by a positive integer leaves its ray alone and multiplies its size, so
  reduction identifies exactly the pairs that differ by a positive scale.
-/

namespace Cott.IR

/-- A pair split into its ray and its size. -/
structure Reduced where
  /-- The pair divided by its size. -/
  ray : Q
  /-- The common factor divided out: `gcd(num, den)`. -/
  size : ℕ
  deriving DecidableEq, Repr

/-- Divide out the common size, and keep it. -/
def reduce (x : Q) : Reduced :=
  ⟨⟨x.num / Int.gcd x.num x.den, x.den / Int.gcd x.num x.den⟩, Int.gcd x.num x.den⟩

/-- Put the size back. -/
def Reduced.lift (r : Reduced) : Q := Q.scale r.size r.ray

/-- Reduction loses nothing: its residue, the size, puts the pair back. -/
theorem lift_reduce (x : Q) : (reduce x).lift = x := by
  ext
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

/-- Off `0 ÷ 0`, the ray is coprime. -/
theorem coprime_reduce (x : Q) (hx : x ≠ ⟨0, 0⟩) :
    Int.gcd (reduce x).ray.num (reduce x).ray.den = 1 := by
  apply Int.gcd_div_gcd_div_gcd
  rw [Int.gcd_pos_iff]
  by_contra h
  push Not at h
  exact hx (Q.ext h.1 h.2)

/-- A positive scale changes the size and not the ray. -/
theorem reduce_scale (k : ℕ) (hk : 0 < k) (x : Q) :
    reduce (Q.scale k x) = ⟨(reduce x).ray, k * (reduce x).size⟩ := by
  have hg : Int.gcd (k * x.num) (k * x.den) = k * Int.gcd x.num x.den := by
    rw [Int.gcd_mul_left]; simp
  simp only [reduce, Q.scale, hg, Reduced.mk.injEq, and_true]
  ext <;> simp only [Nat.cast_mul] <;> rw [Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hk)]

example : reduce ⟨2, 4⟩ = ⟨⟨1, 2⟩, 2⟩ := by decide
example : reduce ⟨-1, -2⟩ = ⟨⟨-1, -2⟩, 1⟩ := by decide

end Cott.IR
