import CottLean.T.Residue
import CottLean.T.MediantTree
import CottLean.T.Remainder
import CottLean.T.Channels

/-!
# A quotient with its residual kept

A quotient forgets something. Written down beside the quotient's value, what it forgets is the
*residual*, and the two together hold exactly what the value held. Then a quotient can be applied at
once and nothing is lost.

## The ray quotient

Every pair but `0ω` is its coprime pair, the mediant-tree node, scaled by `k = gcd(p, q) > 0`:

```
p/q  =  ((p₀, q₀), k)        p = k·p₀,  q = k·q₀
```

`ray x` is `(p₀, q₀)` and `size x` is `k` (`scale_size_ray`). The split is unique (`split_unique`), the
node is reached by the mediant tree (`ray_mem_range_reach`), and `k` is a residue:
`x = ray x + residue k` (`eq_ray_plus_residue`). `2/4 = ((1, 2), 2)`. `0ω` has size `0` and no ray
(`size_eq_zero_iff`).

The residuals stack. The ray forgets the size; the ratio forgets the sign as well, and `x` and
`oplusInverse x` have one size and opposite rays (`size_oplusInverse`, `ray_oplusInverse`):

| quotient | forgets | residual |
|---|---|---|
| `T` → ray | the size | `k > 0` |
| ray → ratio | the sign | `±1` |
| `T` → ratio | both | `k ≠ 0` |

## How `⊗` and `⊕` treat it

* **`⊗` respects the ray.** `x ⊗ y = (k_x·k_y)·(ray x ⊗ ray y)` (`otimes_split`), so the ray of a product
  is a function of the rays (`ray_otimes`). The residuals multiply, with one more factor where the
  product of two coprime pairs is not coprime: `size (x ⊗ y) = k_x · k_y · size (ray x ⊗ ray y)`
  (`size_otimes`). `1/1 ⊗ (−1)/1 = 0/2`, sizes `1` and `1`, product size `2` (`size_otimes_example`).
* **`⊕` does not.** `x ⊕ y = k_x·ray x ⊕ k_y·ray y` (`oplus_split`) reads the residuals, and no function of
  the rays alone gives the sum's ray (`ray_oplus_not_function`): `1/2` and `2/4` have one ray, and `⊕ 1/0`
  sends them to `2/2` and `3/4`.

## How `%` treats it

`a % b = a − b·⌊a/b⌋` (`T/Remainder.lean`) splits `a` in two, and each part meets the size differently:

* **`%` carries the size.** It is of degree `1`: `a % b = k·(a₀ % b₀)` (`mod_split`).
* **`⌊a/b⌋` ignores it.** It is of degree `0`: the floor of `p/q` is the floor of `p₀/q₀` (`floorQuot_split`).
* **The floor is `%`'s own residual.** `%` is the quotient by `b`, and what it forgets is `⌊a/b⌋`:
  `a = b·⌊a/b⌋ + a % b` (`a_eq_floorQuot_mod`), so the two together give the pair back.
* **The walk computes the size.** `(a, b) ↦ (b, a % b)` ends at `(±k, 0)` (`euclid_size`): Euclid's walk
  reads the ray's residual off the pair.

## How `log_b` treats it

`L_b(p, q) = (log_b N, turn)` (`T/LogPair.lean`):

* **The size moves the scale, additively.** `log_b N(p, q) = log_b N(p₀, q₀) + log_b k²` (`logScale_split`).
  The log turns the multiplicative residual into an added one.
* **The turn is the ray.** `turn(p, q) = turn(p₀, q₀)` (`turn_split`).
* **The carry is `log`'s own residual.** The turn is kept in `(−1/2, 1/2]`, so `⊗` adds turns only up to a
  whole turn. `turnCarry x y` is that whole number, and with it written down the turn adds exactly
  (`turn_pairOtimes_carry`) and `L` takes `⊗` to `+` with nothing dropped (`L_pairOtimes_carry`).
* **The carry is decided in integers.** A turn is in `(0, 1/2]` exactly when the pair is in the upper
  half-plane or on the negative real axis (`upper`, `turn_pos_iff`), and below `0` exactly when `p < 0`
  (`turn_neg_iff`). Two turns in `(0, 1/2]` add past a half turn exactly when `x ⊗ y` is not `upper`, and
  two below `0` add to a half turn or past it exactly when `x ⊗ y` is `upper`. So `T.carry` reads three
  half-planes and nothing else, with no π (`turn_otimes_carry`), and it is `turnCarry` on the integers
  (`turnCarry_eq_carry`). `−1 ⊗ −1` carries `1`, `−i ⊗ −i` carries `−1`, `i ⊗ i` carries `0`
  (`carry_examples`).
-/

namespace T

/-! ## The ray quotient and its residual -/

/-- The ray quotient's residual: the size `k = gcd(p, q)`. -/
def size (x : T) : ℕ := Int.gcd x.p x.q

/-- The ray quotient's value: the coprime pair `(p₀, q₀)`, the mediant-tree node. -/
def ray (x : T) : T := ⟨x.p / x.size, x.q / x.size⟩

theorem size_eq_zero_iff (x : T) : x.size = 0 ↔ x = «0ω» := by
  rw [size, Int.gcd_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact T.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem size_pos {x : T} (hx : x ≠ «0ω») : 0 < x.size :=
  Nat.pos_of_ne_zero fun h => hx ((size_eq_zero_iff x).mp h)

/-- The pair is its ray scaled by its size. -/
theorem scale_size_ray (x : T) : scale x.size (ray x) = x := by
  ext <;> simp only [scale, ray, size]
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

theorem ray_coprime {x : T} (hx : x ≠ «0ω») : IsCoprime (ray x).p (ray x).q := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact Int.gcd_div_gcd_div_gcd (size_pos hx)

theorem ray_mem_range_reach {x : T} (hx : x ≠ «0ω») : ray x ∈ Set.range reach := by
  rw [range_reach]; exact ray_coprime hx

theorem size_scale (k : ℤ) (x : T) : (scale k x).size = k.natAbs * x.size := by
  simp only [size, scale, Int.gcd_mul_left]

theorem ray_scale {k : ℤ} (hk : 0 < k) (x : T) : ray (scale k x) = ray x := by
  have hs : ((scale k x).size : ℤ) = k * x.size := by
    rw [size_scale, Nat.cast_mul, Int.natAbs_of_nonneg hk.le]
  ext
  · change k * x.p / ((scale k x).size : ℤ) = x.p / x.size
    rw [hs, Int.mul_ediv_mul_of_pos _ _ hk]
  · change k * x.q / ((scale k x).size : ℤ) = x.q / x.size
    rw [hs, Int.mul_ediv_mul_of_pos _ _ hk]

theorem ray_of_coprime {y : T} (hy : IsCoprime y.p y.q) : ray y = y := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hy
  ext <;> simp [ray, size, hy]

/-- The split is unique: a positive multiple of a coprime pair has that multiple as its size and that pair
as its ray. -/
theorem split_unique {x y : T} {k : ℤ} (hy : IsCoprime y.p y.q) (hk : 0 < k) (h : scale k y = x) :
    (x.size : ℤ) = k ∧ ray x = y := by
  subst h
  have h1 : y.size = 1 := by rw [size, ← Int.isCoprime_iff_gcd_eq_one]; exact hy
  refine ⟨?_, by rw [ray_scale hk, ray_of_coprime hy]⟩
  rw [size_scale, h1, mul_one]; exact Int.natAbs_of_nonneg hk.le

/-- The size is a residue: the pair is its ray with the residue `k` added. -/
theorem eq_ray_plus_residue (x : T) : x = ray x + residue x.size := by
  rw [plus_residue, scale_size_ray]

theorem ray_ne_zeroOmega {x : T} (hx : x ≠ «0ω») : ray x ≠ «0ω» := by
  intro h
  have := ray_coprime hx
  rw [h] at this
  simp [«0ω», Int.isCoprime_iff_gcd_eq_one] at this

/-! ### The ratio's further residual: the sign -/

theorem size_oplusInverse (x : T) : (oplusInverse x).size = x.size := by
  simp [size, oplusInverse]

theorem ray_oplusInverse (x : T) : ray (oplusInverse x) = oplusInverse (ray x) := by
  ext
  · change -x.p / ((oplusInverse x).size : ℤ) = -(x.p / x.size)
    rw [size_oplusInverse]; exact Int.neg_ediv_of_dvd (Int.gcd_dvd_left _ _)
  · change -x.q / ((oplusInverse x).size : ℤ) = -(x.q / x.size)
    rw [size_oplusInverse]; exact Int.neg_ediv_of_dvd (Int.gcd_dvd_right _ _)

example : ray ⟨2, 4⟩ = ⟨1, 2⟩ ∧ size ⟨2, 4⟩ = 2 := by decide

/-! ## `⊗` respects the ray -/

theorem scale_otimes_scale (a b : ℤ) (x y : T) : scale a x ⊗ scale b y = scale (a * b) (x ⊗ y) := by
  ext <;> simp [scale, otimes] <;> ring

theorem otimes_split (x y : T) : x ⊗ y = scale (x.size * y.size : ℕ) (ray x ⊗ ray y) := by
  conv_lhs => rw [← scale_size_ray x, ← scale_size_ray y]
  rw [scale_otimes_scale]; push_cast; rfl

/-- The ray of a product is a function of the rays. -/
theorem ray_otimes {x y : T} (hx : x ≠ «0ω») (hy : y ≠ «0ω») : ray (x ⊗ y) = ray (ray x ⊗ ray y) := by
  rw [otimes_split, ray_scale (by exact_mod_cast Nat.mul_pos (size_pos hx) (size_pos hy))]

/-- The residuals multiply, with the size of the product of the rays as one more factor. -/
theorem size_otimes (x y : T) : (x ⊗ y).size = x.size * y.size * (ray x ⊗ ray y).size := by
  rw [otimes_split, size_scale, Int.natAbs_natCast]

/-- `1/1 ⊗ (−1)/1 = 0/2`: two coprime pairs whose product has size `2`. -/
theorem size_otimes_example :
    size ⟨1, 1⟩ = 1 ∧ size ⟨-1, 1⟩ = 1 ∧ (⟨1, 1⟩ ⊗ ⟨-1, 1⟩ : T) = ⟨0, 2⟩ ∧ size ⟨0, 2⟩ = 2 := by decide

/-! ## `⊕` reads the residuals -/

theorem oplus_split (x y : T) : (x ⊕ y) = (scale x.size (ray x) ⊕ scale y.size (ray y)) := by
  rw [scale_size_ray, scale_size_ray]

/-- No function of the rays gives the ray of a sum: `1/2` and `2/4` have one ray, and `⊕ 1/0` sends them
to `2/2` and `3/4`. -/
theorem ray_oplus_not_function : ¬ ∃ f : T → T → T, ∀ x y, ray (x ⊕ y) = f (ray x) (ray y) := by
  rintro ⟨f, hf⟩
  have h1 := hf ⟨1, 2⟩ ⟨1, 0⟩
  have h2 := hf ⟨2, 4⟩ ⟨1, 0⟩
  have e : ray (⟨2, 4⟩ : T) = ray ⟨1, 2⟩ := by decide
  rw [e, ← h1] at h2
  revert h2; decide

/-! ## `%` carries the size, `⌊a/b⌋` ignores it -/

open T.ZeroScale (OrderPair)

/-- The pair as the `(a, b)` that `%` reads. -/
def toOrder (x : T) : OrderPair := ⟨x.p, x.q⟩

theorem toOrder_eq_smul (x : T) : toOrder x = ⟨(x.size : ℤ) * (ray x).p, (x.size : ℤ) * (ray x).q⟩ := by
  conv_lhs => rw [← scale_size_ray x]
  rfl

/-- `%` is of degree `1`: `a % b = k·(a₀ % b₀)`. -/
theorem mod_split {x : T} (hx : x ≠ «0ω») :
    (toOrder x).mod = (toOrder (ray x)).mod.map ((x.size : ℤ) * ·) := by
  rw [toOrder_eq_smul]
  exact OrderPair.mod_smul (x := toOrder (ray x)) (by exact_mod_cast (size_pos hx).ne')

/-- `⌊a/b⌋`, where there is a ratio: what `%` forgets. -/
def _root_.T.ZeroScale.OrderPair.floorQuot (x : OrderPair) : Option ℤ := x.value.map fun v : ℚ => ⌊v⌋

/-- The floor and the remainder together give `a` back: `a = b·⌊a/b⌋ + a % b`. -/
theorem a_eq_floorQuot_mod {x : OrderPair} {n r : ℤ} (hn : x.floorQuot = some n) (hr : x.mod = some r) :
    x.a = x.b * n + r := by
  simp only [OrderPair.floorQuot, OrderPair.mod, Option.map_eq_some_iff] at hn hr
  obtain ⟨v, hv, rfl⟩ := hn
  obtain ⟨v', hv', rfl⟩ := hr
  rw [hv] at hv'; cases hv'
  ring

/-- `⌊a/b⌋` is of degree `0`: the floor of `p/q` is the floor of `p₀/q₀`. -/
theorem floorQuot_split {x : T} (hx : x ≠ «0ω») : (toOrder x).floorQuot = (toOrder (ray x)).floorQuot := by
  rw [toOrder_eq_smul, OrderPair.floorQuot, OrderPair.floorQuot]
  exact congrArg _ (OrderPair.value_smul (x := toOrder (ray x)) (by exact_mod_cast (size_pos hx).ne'))

/-- Euclid's walk ends at `(±k, 0)`: it reads the ray's residual off the pair. -/
theorem euclid_size (x : T) :
    (OrderPair.euclid (toOrder x)).b = 0 ∧ (OrderPair.euclid (toOrder x)).a.natAbs = x.size :=
  ⟨OrderPair.euclid_b _, OrderPair.euclid_a _⟩

end T

/-! ## `log_b`: the size moves the scale, the turn is the ray, the carry is `log`'s own residual -/

namespace T.Unquotiented

open Complex

private theorem cast_split (x : T) :
    ((x.p : ℝ), (x.q : ℝ)) = scaleBy (x.size : ℝ) (((T.ray x).p : ℝ), ((T.ray x).q : ℝ)) := by
  have hp := congrArg T.p (T.scale_size_ray x)
  have hq := congrArg T.q (T.scale_size_ray x)
  simp only [T.scale] at hp hq
  ext
  · simp only [scaleBy]; rw [← hp]; push_cast; ring
  · simp only [scaleBy]; rw [← hq]; push_cast; ring

private theorem C_ray_ne {x : T} (hx : x ≠ «0ω») : C (T.ray x).p (T.ray x).q ≠ 0 := by
  intro h
  apply T.ray_ne_zeroOmega hx
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [C, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at hr hi
  exact T.ext hi hr

/-- The size moves the scale by `log_b k²`, added. -/
theorem logScale_split (b : ℝ) {x : T} (hx : x ≠ «0ω») :
    logScale b x.p x.q = logScale b (T.ray x).p (T.ray x).q + Real.logb b ((x.size : ℝ) ^ 2) := by
  have hk : (x.size : ℝ) ≠ 0 := by exact_mod_cast (T.size_pos hx).ne'
  have h := logScale_scaleBy b hk (x := (((T.ray x).p : ℝ), ((T.ray x).q : ℝ))) (C_ray_ne hx)
  rw [← cast_split] at h
  exact h

/-- The turn is the ray's. -/
theorem turn_split (x : T) : turn x.p x.q = turn (T.ray x).p (T.ray x).q := by
  by_cases hx : x = «0ω»
  · subst hx; rfl
  have h := turn_scaleBy (k := (x.size : ℝ)) (by exact_mod_cast T.size_pos hx)
    (((T.ray x).p : ℝ), ((T.ray x).q : ℝ))
  rw [← cast_split] at h
  exact h

/-- The carry: the whole turns `⊗` drops when it keeps the turn in `(−1/2, 1/2]`. -/
noncomputable def turnCarry (x y : ℝ × ℝ) : ℤ :=
  ⌊turn x.1 x.2 + turn y.1 y.2 - turn (pairOtimes x y).1 (pairOtimes x y).2 + 1 / 2⌋

/-- With the carry written down, the turn adds exactly. -/
theorem turn_pairOtimes_carry {x y : ℝ × ℝ} (hx : C x.1 x.2 ≠ 0) (hy : C y.1 y.2 ≠ 0) :
    turn (pairOtimes x y).1 (pairOtimes x y).2 = turn x.1 x.2 + turn y.1 y.2 - turnCarry x y := by
  obtain ⟨k, hk⟩ := turn_pairOtimes hx hy
  have hc : turnCarry x y = -k := by
    rw [turnCarry, hk, Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [hk, hc]; push_cast; ring

/-- So `L` takes `⊗` to `+` with nothing dropped. -/
theorem L_pairOtimes_carry (b : ℝ) {x y : ℝ × ℝ} (hx : C x.1 x.2 ≠ 0) (hy : C y.1 y.2 ≠ 0) :
    L b (pairOtimes x y).1 (pairOtimes x y).2 + ((0 : ℝ), (turnCarry x y : ℝ)) = L b x.1 x.2 + L b y.1 y.2 := by
  ext
  · simp [L, logScale_pairOtimes b hx hy]
  · simp [L, turn_pairOtimes_carry hx hy]

end T.Unquotiented

/-! ## The carry in integers -/

namespace T

open Complex

/-- The turn is in `(0, 1/2]`: the open upper half-plane, with the negative real axis. -/
def upper (x : T) : Bool := decide (0 < x.p ∨ (x.p = 0 ∧ x.q < 0))

/-- The carry, read off three half-planes: `1` when two turns in `(0, 1/2]` add past a half turn, `−1`
when two turns below `0` add to a half turn or past it, `0` otherwise. -/
def carry (x y : T) : ℤ :=
  if upper x && upper y && !upper (x ⊗ y) then 1
  else if decide (x.p < 0) && decide (y.p < 0) && upper (x ⊗ y) then -1 else 0

theorem turn_pos_iff (x : T) : 0 < turn x ↔ upper x = true := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [turn, lt_div_iff₀ hπ, zero_mul, theta, lt_iff_le_and_ne, ne_comm, Ne, arg_nonneg_iff,
    arg_eq_zero_iff, toC_re, toC_im]
  simp only [upper, decide_eq_true_eq]
  norm_cast
  omega

theorem turn_neg_iff (x : T) : turn x < 0 ↔ x.p < 0 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [turn, div_lt_iff₀ hπ, zero_mul, theta, arg_neg_iff, toC_im, Int.cast_lt_zero]

theorem neg_half_lt_turn (x : T) : -(1 / 2) < turn x := by
  have hπ := Real.pi_pos
  rw [turn, lt_div_iff₀ (by positivity), theta]; linarith [neg_pi_lt_arg (toC x)]

theorem turn_le_half (x : T) : turn x ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  rw [turn, div_le_iff₀ (by positivity), theta]; linarith [arg_le_pi (toC x)]

private theorem C_ne {x : T} (hx : x ≠ «0ω») : Unquotiented.C x.p x.q ≠ 0 := by
  intro h
  apply hx
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Unquotiented.C, Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at hr hi
  exact T.ext hi hr

private theorem cast_otimes (x y : T) :
    Unquotiented.pairOtimes ((x.p : ℝ), (x.q : ℝ)) ((y.p : ℝ), (y.q : ℝ)) =
      (((x ⊗ y).p : ℝ), ((x ⊗ y).q : ℝ)) := by
  ext <;> simp [Unquotiented.pairOtimes, otimes]

/-- **The carry, exactly, in integers**: with it written down, `⊗` adds turns with nothing dropped. -/
theorem turn_otimes_carry {x y : T} (hx : x ≠ «0ω») (hy : y ≠ «0ω») :
    turn (x ⊗ y) = turn x + turn y - carry x y := by
  obtain ⟨k, hk⟩ := Unquotiented.turn_pairOtimes (x := ((x.p : ℝ), (x.q : ℝ))) (y := ((y.p : ℝ), (y.q : ℝ))) (C_ne hx) (C_ne hy)
  rw [cast_otimes] at hk
  change turn (x ⊗ y) = turn x + turn y + k at hk
  have ax := neg_half_lt_turn x
  have bx := turn_le_half x
  have ay := neg_half_lt_turn y
  have b_y := turn_le_half y
  have az := neg_half_lt_turn (x ⊗ y)
  have bz := turn_le_half (x ⊗ y)
  have pa := turn_pos_iff x
  have pb := turn_pos_iff y
  have pc := turn_pos_iff (x ⊗ y)
  have na := turn_neg_iff x
  have nb := turn_neg_iff y
  suffices hc : carry x y = -k by rw [hk, hc]; push_cast; ring
  cases hux : upper x <;> cases huy : upper y <;> cases huz : upper (x ⊗ y) <;>
    by_cases hpx : x.p < 0 <;> by_cases hpy : y.p < 0 <;>
    simp only [hux, huy, huz, hpx, hpy, Bool.false_eq_true, iff_false, iff_true, not_lt] at pa pb pc na nb <;>
    simp only [carry, hux, huy, huz, hpx, hpy, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_true, if_false] <;>
    rcases (show k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h | h | h <;>
    first
    | omega
    | (subst h; push_cast at hk; exfalso; linarith)
    | (have hr : (k : ℝ) ≤ -2 := by exact_mod_cast h
       exfalso; linarith)
    | (have hr : (2 : ℝ) ≤ k := by exact_mod_cast h
       exfalso; linarith)

/-- On the integers, the real `turnCarry` is `carry`. -/
theorem turnCarry_eq_carry {x y : T} (hx : x ≠ «0ω») (hy : y ≠ «0ω») :
    Unquotiented.turnCarry ((x.p : ℝ), (x.q : ℝ)) ((y.p : ℝ), (y.q : ℝ)) = carry x y := by
  have h1 := Unquotiented.turn_pairOtimes_carry (x := ((x.p : ℝ), (x.q : ℝ))) (y := ((y.p : ℝ), (y.q : ℝ))) (C_ne hx) (C_ne hy)
  rw [cast_otimes] at h1
  change turn (x ⊗ y) = turn x + turn y - _ at h1
  have h2 := turn_otimes_carry hx hy
  have h : ((Unquotiented.turnCarry ((x.p : ℝ), (x.q : ℝ)) ((y.p : ℝ), (y.q : ℝ)) : ℤ) : ℝ) = carry x y := by
    linarith
  exact_mod_cast h

/-- `−1 ⊗ −1` carries `1`, `−i ⊗ −i` carries `−1`, `i ⊗ i` carries `0`. -/
theorem carry_examples : carry «_0» «_0» = 1 ∧ carry «-ω» «-ω» = -1 ∧ carry «ω» «ω» = 0 := by decide

end T
