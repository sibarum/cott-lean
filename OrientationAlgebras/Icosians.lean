import OrientationAlgebras.Orders

/-!
# The icosians

Over ℚ no quaternion order does better than Hurwitz's 24 units (`Orders.lean`). With coordinates in
`ℤ[φ]`, `φ² = φ + 1`, Hamilton's algebra holds the **icosians**: 120 units, which turn space as the rotation
group of the icosahedron, the largest finite group of turns there is.

`ℤ[φ]` is kept as pairs `p + q·φ` of integers (`Gold`). An icosian unit is stored doubled, `D = 2u`, as
everywhere in this experiment, so nothing is divided:

* the 8 elements with one coordinate `±2` and the rest `0`;
* the 16 with every coordinate `±1`;
* the 96 even permutations of `(0, ±1, ±(φ − 1), ±φ)`.

The first 24 are Hurwitz's units.

## What is proved

* `icosian_card`, `icosian_nodup`, `icosian_norm`: 120 distinct elements, each of norm 1 (doubled norm `4`).
* `icosian_star`: the conjugate of each is one, and is its inverse.
* `icosian_closed`: **the product of two icosians is an icosian** (exactly twice one, doubled), so they form a
  group. Rather than check all 14,400 products, it multiplies the 120 by two generators (`gen_mul`), writes each
  icosian as a word in them (`word_table`), and lets associativity over `ℤ[φ]` (`GQuat.mul_assoc'`) do the rest.
* `icosian_hurwitz`: the 24 with integer coordinates are the Hurwitz units.
* `icosian_pairs`: units come in opposite pairs, and a pair turns alike.
* `icosian_kinds`: one identity, 15 half turns, 20 thirds, 12 fifths and 12 two-fifths, each from a pair of units.
  That is the icosahedral group (the rotations of the icosahedron are 1 + 15 + 20 + 24).

**The fifths are new.** Their cosines are `cos 72° = (φ − 1)/2` and `cos 144° = −φ/2`. These are not rational,
so no algebra over ℚ makes them exact (Niven). In `ℤ[φ]` they are exact, unquotiented as `c = 2φ − 2` and
`c = −2φ` against `N = 4`.

Not proved here: that these 120 are *all* the units of the icosian ring (established); the laws of
`Twisted.lean` other than associativity, with coordinates in `ℤ[φ]`; and that only `±1` turn nothing, which would
make the 60 pairs 60 distinct turns. The facts about the 120 are checked by computation.
-/

namespace OrientationAlgebras

/-- `p + q·φ`, with `φ² = φ + 1`. -/
@[ext] structure Gold where
  p : ℤ
  q : ℤ
deriving DecidableEq, Repr

namespace Gold

def add (x y : Gold) : Gold := ⟨x.p + y.p, x.q + y.q⟩
def neg (x : Gold) : Gold := ⟨-x.p, -x.q⟩
def sub (x y : Gold) : Gold := ⟨x.p - y.p, x.q - y.q⟩
/-- `(p + qφ)(r + sφ) = (pr + qs) + (ps + qr + qs)φ`. -/
def mul (x y : Gold) : Gold := ⟨x.p * y.p + x.q * y.q, x.p * y.q + x.q * y.p + x.q * y.q⟩

instance : Add Gold := ⟨add⟩
instance : Neg Gold := ⟨neg⟩
instance : Sub Gold := ⟨sub⟩
instance : Mul Gold := ⟨mul⟩
instance : OfNat Gold n := ⟨⟨n, 0⟩⟩

/-- `φ`. -/
def phi : Gold := ⟨0, 1⟩

/-- Half of each part. -/
def halve (x : Gold) : Gold := ⟨x.p / 2, x.q / 2⟩

@[simp] theorem p_add (x y : Gold) : (x + y).p = x.p + y.p := rfl
@[simp] theorem q_add (x y : Gold) : (x + y).q = x.q + y.q := rfl
@[simp] theorem p_neg (x : Gold) : (-x).p = -x.p := rfl
@[simp] theorem q_neg (x : Gold) : (-x).q = -x.q := rfl
@[simp] theorem p_sub (x y : Gold) : (x - y).p = x.p - y.p := rfl
@[simp] theorem q_sub (x y : Gold) : (x - y).q = x.q - y.q := rfl
@[simp] theorem p_mul (x y : Gold) : (x * y).p = x.p * y.p + x.q * y.q := rfl
@[simp] theorem q_mul (x y : Gold) : (x * y).q = x.p * y.q + x.q * y.p + x.q * y.q := rfl
@[simp] theorem p_halve (x : Gold) : x.halve.p = x.p / 2 := rfl
@[simp] theorem q_halve (x : Gold) : x.halve.q = x.q / 2 := rfl

end Gold

open Gold

/-- A quaternion of Hamilton's algebra with coordinates in `ℤ[φ]`. -/
@[ext] structure GQuat where
  w : Gold
  x : Gold
  y : Gold
  z : Gold
deriving DecidableEq, Repr

namespace GQuat

/-- Hamilton's product, `i² = j² = k² = ijk = −1`. -/
def mul (P Q : GQuat) : GQuat :=
  ⟨P.w * Q.w - P.x * Q.x - P.y * Q.y - P.z * Q.z,
   P.w * Q.x + P.x * Q.w + P.y * Q.z - P.z * Q.y,
   P.w * Q.y + P.y * Q.w + P.z * Q.x - P.x * Q.z,
   P.w * Q.z + P.z * Q.w + P.x * Q.y - P.y * Q.x⟩

def star (Q : GQuat) : GQuat := ⟨Q.w, -Q.x, -Q.y, -Q.z⟩
def neg (Q : GQuat) : GQuat := ⟨-Q.w, -Q.x, -Q.y, -Q.z⟩
def halve (Q : GQuat) : GQuat := ⟨Q.w.halve, Q.x.halve, Q.y.halve, Q.z.halve⟩
def double (Q : GQuat) : GQuat := ⟨Q.w + Q.w, Q.x + Q.x, Q.y + Q.y, Q.z + Q.z⟩

def nrm (Q : GQuat) : Gold := Q.w * Q.w + Q.x * Q.x + Q.y * Q.y + Q.z * Q.z
/-- `N·cos θ` of the turn, unquotiented. -/
def cosNum (Q : GQuat) : Gold := Q.w * Q.w - (Q.x * Q.x + Q.y * Q.y + Q.z * Q.z)

def turn (Q V : GQuat) : GQuat := mul (mul Q V) (star Q)

/-- The turn on `i`, `j` and `k`. -/
def turns (Q : GQuat) : GQuat × GQuat × GQuat :=
  (turn Q ⟨0, 1, 0, 0⟩, turn Q ⟨0, 0, 1, 0⟩, turn Q ⟨0, 0, 0, 1⟩)


/-- The identity, doubled. -/
def one2 : GQuat := ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The product is associative, with coordinates in `ℤ[φ]` as over `ℤ`. -/
theorem mul_assoc' (P Q R : GQuat) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  ext <;> simp only [mul, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub, Gold.p_mul, Gold.q_mul] <;> ring

theorem double_mul (X F : GQuat) : X.double.mul F = (X.mul F).double := by
  ext <;> simp only [mul, double, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub, Gold.p_mul, Gold.q_mul] <;> ring

theorem mul_double (X F : GQuat) : X.mul F.double = (X.mul F).double := by
  ext <;> simp only [mul, double, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub, Gold.p_mul, Gold.q_mul] <;> ring

theorem one2_mul (X : GQuat) : one2.mul X = X.double := by
  ext <;> simp only [mul, double, one2, Gold.p_add, Gold.q_add, Gold.p_sub, Gold.q_sub, Gold.p_mul,
    Gold.q_mul] <;> ring

theorem halve_double (X : GQuat) : X.double.halve = X := by
  ext <;> simp only [halve, double, Gold.p_add, Gold.q_add, Gold.p_halve, Gold.q_halve] <;> omega

theorem double_injective {X Y : GQuat} (h : X.double = Y.double) : X = Y := by
  rw [← halve_double X, h, halve_double]

end GQuat

open GQuat

/-! ## The 120 -/

def signs : List Gold := [1, -1]

/-- One coordinate `±2`. -/
def axisUnits : List GQuat :=
  [⟨2, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, -2, 0, 0⟩,
   ⟨0, 0, 2, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 0, -2⟩]

/-- Every coordinate `±1`. -/
def cornerUnits : List GQuat :=
  signs.flatMap fun a => signs.flatMap fun b => signs.flatMap fun c => signs.map fun d => ⟨a, b, c, d⟩

/-- The twelve even permutations of four places. -/
def evenPerms : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 1, 3, 0], [2, 3, 0, 1], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]

/-- The values `0, 1, φ − 1, φ`, with signs `s₁, s₂, s₃` on the nonzero ones. -/
def goldValues (s₁ s₂ s₃ : Gold) : Fin 4 → Gold
  | 0 => 0
  | 1 => s₁
  | 2 => s₂ * (phi - 1)
  | 3 => s₃ * phi

/-- Place the values by a permutation: coordinate `n` gets value `π n`. -/
def place (π : List (Fin 4)) (v : Fin 4 → Gold) : GQuat :=
  ⟨v (π.getD 0 0), v (π.getD 1 0), v (π.getD 2 0), v (π.getD 3 0)⟩

/-- The even permutations of `(0, ±1, ±(φ − 1), ±φ)`. -/
def goldUnits : List GQuat :=
  evenPerms.flatMap fun π => signs.flatMap fun s₁ => signs.flatMap fun s₂ => signs.map fun s₃ =>
    place π (goldValues s₁ s₂ s₃)

/-- The icosians, doubled. -/
def icosians : List GQuat := axisUnits ++ cornerUnits ++ goldUnits

/-- The same 120, written out. -/
def icosianTable : List GQuat := [
⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩⟩,
⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩⟩,
⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩⟩,
⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩,
⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩⟩,
⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩⟩,
⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩⟩,
⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
⟨⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
⟨⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
⟨⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
⟨⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
⟨⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
⟨⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
⟨⟨1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩,
⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩,
⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩,
⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩,
⟨⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
⟨⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
⟨⟨1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
⟨⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
⟨⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
⟨⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨1, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨1, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩⟩,
⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩⟩,
⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩⟩,
⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩,
⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
⟨⟨0, 1⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, -1⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, -1⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, -1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩,
⟨⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
]

theorem icosians_eq : icosians = icosianTable := by decide +kernel

theorem icosian_card : icosians.length = 120 := by rw [icosians_eq]; decide +kernel

theorem icosian_nodup : icosians.Nodup := by rw [icosians_eq]; decide +kernel

theorem icosian_norm : ∀ D ∈ icosians, nrm D = 4 := by rw [icosians_eq]; decide +kernel

/-- The conjugate of an icosian is one: the inverse, as `D·D̄ = 4 = one2.double`. -/
theorem icosian_star : ∀ D ∈ icosians, D.star ∈ icosians ∧ D.mul D.star = one2.double := by
  rw [icosians_eq]; decide +kernel

/-! ## Closure, from two generators

Checking all 14,400 products is slow in the kernel. Two icosians generate them all, so it is enough to multiply
the 120 by those two (`gen_mul`), write each icosian as a word in them (`word_table`), and let associativity do
the rest (`word_spec`). -/

/-- Two generators, `½(1 + i + j + k)` and `½(φ + (φ − 1)i + j)`, doubled, and the identity. -/
def gen : Nat → GQuat
  | 0 => ⟨1, 1, 1, 1⟩
  | 1 => ⟨phi, ⟨-1, 1⟩, 1, 0⟩
  | _ => one2

/-- A word in the generators, multiplied out, doubled: `gen i` times the rest. -/
def word : List Nat → GQuat
  | [] => one2
  | i :: w => ((gen i).mul (word w)).halve

/-- A word for each icosian, in the order of the table. -/
def words : List (List Nat) := [
[],
[0, 0, 0],
[1, 0, 0, 1, 1, 0, 0, 0, 0],
[1, 0, 0, 1, 1, 0],
[1, 1, 1, 0, 0, 1, 0, 0, 0],
[1, 1, 1, 0, 0, 1],
[0, 1, 1, 1, 0, 0, 1, 0, 0],
[0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
[0],
[1, 0, 0, 1, 1, 0, 0, 0],
[0, 1, 1, 1, 0, 0, 1, 0],
[0, 1, 1, 1, 0, 0, 1],
[1, 1, 1, 0, 0, 1, 0, 0],
[1, 0, 0, 1, 1, 0, 0],
[1, 1, 1, 0, 0, 1, 0],
[0, 0, 0, 0, 0],
[0, 0],
[1, 1, 1, 0, 0, 1, 0, 0, 0, 0],
[1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
[1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
[0, 1, 1, 1, 0, 0, 1, 0, 0, 0],
[0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0],
[1, 0, 0, 1, 1],
[0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0],
[1, 0, 0, 1, 1, 0, 0, 1, 1],
[0, 0, 1, 1, 0, 0, 1, 0, 0],
[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
[0, 1, 1, 0, 0, 1, 1, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
[0, 0, 1, 0, 0],
[0, 1],
[1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
[0, 1, 1, 0, 0, 1, 0, 0, 0],
[1, 1, 0, 0, 1, 1],
[1, 1, 0, 0, 1, 1, 0, 0, 0],
[0, 1, 1, 0, 0, 1],
[1, 1, 0, 0, 1, 1, 0, 0, 1],
[0, 1, 0, 0, 0],
[1, 0],
[0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
[1, 1, 0, 0, 1, 0, 0, 0, 0],
[0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
[0, 0, 1, 1, 0, 0, 1, 1, 0],
[1, 1, 0, 0, 1, 0],
[1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
[1, 0, 0, 0, 0],
[1, 1, 1, 0, 0, 0, 0, 0],
[0, 1, 1, 0, 0, 1, 0],
[1, 1, 0, 0, 1, 0, 0, 0],
[0, 1, 1, 0, 0, 0],
[0, 1, 1],
[1, 1, 0, 0, 1],
[0, 1, 1, 0, 0, 1, 0, 0, 0, 0],
[1, 1, 1, 0, 0],
[0, 1, 1, 1, 0, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 1],
[0, 1, 1, 0, 0, 1, 0, 0],
[0, 0, 1, 1, 0, 0],
[0, 0, 1, 1, 0, 0, 0, 0, 0],
[0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 0, 0, 0],
[0, 1, 1, 1, 0],
[1, 0, 0, 1, 0, 0, 0, 0],
[1, 1, 0, 0, 1, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 0],
[1, 1, 0, 0, 0, 0],
[1, 1, 0],
[0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0],
[1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
[1, 0, 0, 1, 0],
[0, 1, 1, 0, 0, 0, 0, 0],
[1, 0, 0, 1, 1, 0, 0, 1],
[0, 1, 1, 1, 0, 0, 0, 0, 0],
[1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
[0, 1, 1, 0, 0, 1, 1, 0],
[0, 1, 1, 1, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
[0, 1, 1, 0, 0],
[1, 1],
[0, 1, 1, 0, 0, 1, 1],
[1, 1, 1],
[1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
[1, 1, 0, 0, 1, 1, 0, 0],
[1, 1, 1, 0, 0, 0],
[0, 1, 1, 0, 0, 1, 1, 0, 0, 0],
[1, 1, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 0, 0],
[1, 1, 0, 0, 1, 1, 0],
[1, 0, 0, 1, 0, 0, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0],
[0, 0, 1, 1, 0, 0, 1, 1],
[1, 0, 0, 1, 0, 0],
[1, 1, 0, 0, 1, 1, 0, 0, 0, 0],
[0, 0, 1, 1, 0],
[0, 1, 0, 0, 0, 0, 0],
[0, 0, 1],
[0, 1, 1, 0, 0, 0, 0],
[1, 0, 0, 1],
[1, 0, 0, 1, 0, 0, 0],
[0, 1, 1, 0],
[0, 0, 1, 0, 0, 0],
[0, 1, 0, 0],
[0, 0, 1, 0, 0, 0, 0],
[1, 0, 0],
[0, 0, 1, 1, 0, 0, 0],
[1, 1, 1, 0],
[1, 1, 1, 0, 0, 0, 0],
[0, 0, 1, 1],
[1, 0, 0, 0, 0, 0],
[0, 0, 1, 0],
[1],
[0, 1, 0],
[1, 1, 0, 0, 0, 0, 0],
[0, 1, 1, 1],
[0, 1, 1, 1, 0, 0, 0],
[1, 1, 0, 0],
[0, 1, 0, 0, 0, 0],
[1, 0, 0, 0]
]

theorem word_table : words.map word = icosianTable := by decide +kernel

/-- Multiplying the table by `gen i`. -/
def genRow (g : GQuat) : Bool :=
  icosianTable.all fun E => g.mul E == (g.mul E).halve.double && (g.mul E).halve ∈ icosianTable

theorem genRow_ok : ([0, 1, 2].all fun i => genRow (gen i)) = true := by decide +kernel

theorem gen_mul (i : Nat) {E : GQuat} (hE : E ∈ icosianTable) :
    ∃ F ∈ icosianTable, (gen i).mul E = F.double := by
  have h := genRow_ok
  simp only [List.all_eq_true, genRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have key : ∀ j ∈ [0, 1, 2], ∃ F ∈ icosianTable, (gen j).mul E = F.double := fun j hj =>
    ⟨_, (h j hj E hE).2, (h j hj E hE).1⟩
  match i with
  | 0 => exact key 0 (by simp)
  | 1 => exact key 1 (by simp)
  | _ + 2 => exact key 2 (by simp)

/-- Every word is an icosian, and multiplying an icosian by it gives twice an icosian. -/
theorem word_spec : ∀ w : List Nat,
    word w ∈ icosianTable ∧ ∀ t ∈ icosianTable, ∃ u ∈ icosianTable, (word w).mul t = u.double
  | [] => ⟨by decide +kernel, fun t ht => ⟨t, ht, one2_mul t⟩⟩
  | i :: w => by
    obtain ⟨hm, hmul⟩ := word_spec w
    obtain ⟨F, hF, hgF⟩ := gen_mul i hm
    have hw : word (i :: w) = F := by simp only [word, hgF, halve_double]
    refine ⟨hw ▸ hF, fun t ht => ?_⟩
    obtain ⟨u, hu, hwu⟩ := hmul t ht
    obtain ⟨v, hv, hgv⟩ := gen_mul i hu
    refine ⟨v, hv, double_injective ?_⟩
    rw [hw, ← double_mul, ← hgF, mul_assoc', hwu, mul_double, hgv]

/-- **The product of two icosians is an icosian**: exactly twice one, in doubled coordinates. -/
theorem icosian_closed : ∀ D ∈ icosians, ∀ E ∈ icosians, ∃ F ∈ icosians, D.mul E = F.double := by
  rw [icosians_eq]
  intro D hD E hE
  rw [← word_table] at hD
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hD
  exact (word_spec w).2 E hE

/-! ## The turns -/

/-- The 24 with integer coordinates are Hurwitz's units. -/
theorem icosian_hurwitz :
    (icosians.filter fun D => D.w.q == 0 && D.x.q == 0 && D.y.q == 0 && D.z.q == 0).length = 24 := by
  rw [icosians_eq]; decide +kernel

/-- Units come in opposite pairs, and a pair turns alike. -/
theorem icosian_pairs :
    ∀ D ∈ icosians, D.neg ∈ icosians ∧ D.neg ≠ D ∧ GQuat.turns D.neg = GQuat.turns D := by
  rw [icosians_eq]; decide +kernel

/-- **One identity, 15 half turns, 20 thirds, 12 fifths and 12 two-fifths**, each from a pair of units. A turn
has `cos θ = c/4`. A fifth has `c = 2φ − 2`, `cos 72° = (φ − 1)/2`, and a two-fifth `c = −2φ`, `cos 144° = −φ/2`. -/
theorem icosian_kinds :
    (icosians.filter fun D => cosNum D == 4).length = 2 ∧
    (icosians.filter fun D => cosNum D == -4).length = 30 ∧
    (icosians.filter fun D => cosNum D == -2).length = 40 ∧
    (icosians.filter fun D => cosNum D == ⟨-2, 2⟩).length = 24 ∧
    (icosians.filter fun D => cosNum D == ⟨0, -2⟩).length = 24 := by
  rw [icosians_eq]; decide +kernel

end OrientationAlgebras
