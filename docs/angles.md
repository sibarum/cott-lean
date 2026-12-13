# Angles and the mediant

Part of the [cott-lean documentation](../README.md#documentation).

The angle of a pair without π: the angle is the ray, the mediant lies between, the spin cover, the winding
count, dialing a turn and rational trigonometry, and the mediant tree from the four seeds.

**The angle column** (`T/Angle.lean`). `θ(x) = arg(q + p·i)` is a real in `(−π, π]`, and `tan θ = p/q` for
every pair (`tan_theta`). At a quarter turn both sides are Lean's `x/0 = 0`. The nine named values have
the angles of the model's table (`theta_zero`, …, `theta_negOne`). `0ω` has no angle, and the theorems
below exclude it. As an angle mod `2π`:

| operation | angle |
|---|---|
| `x ⊗ y` | `θx + θy` (`angle_otimes`) |
| `-x` | `−θx` (`angle_neg`) |
| `-_x` | `θx + π` (`angle_oplusInverse`) |
| `1/x` | `π/2 − θx` (`angle_reciprocal`) |
| `⊗` power `n` | `n·θx` (`angle_otimesPowNat`) |
| `principal x` | `θx` or `θx + π`, with the same tangent (`angle_principal`, `tan_theta_principal`) |

**The angle is the ray.** Two pairs other than `0ω` have the same θ exactly when they are positive
multiples of one pair (`theta_eq_theta_iff_sameRay`), which is when `det x y = 0` and `dot x y > 0`
(`theta_eq_theta_iff`).

**The mediant lies between.** The angle from `x` to `y` turns the way the sign of `det x y` says
(`sign_angle_sub`). `det x (x ⊕ y)` and `det (x ⊕ y) y` both equal `det x y`, so `x ⊕ y` turns from `x` the
way `y` does, and turns into `y` the same way (`mediant_between`).

**The power off the integers** (`T/AnglePower.lean`). `T(a,b)^r = tan(r·θ)` at any real `r`
(`anglePow`). At every integer `n` it is the ratio of `otimesPower x n` (`anglePow_intCast`). The model's
`tan((c/d)·arctan(a/b))` agrees with it at the integers wherever `b ≠ 0` (`arctanPow_intCast`), because
`arctan(a/b)` is `θ` up to half turns. At `r = 1/2` the half turn shows. `_1` and `-1` have one ratio, so
`arctan` gives both of them `tan(−π/8)`, while their angles give `tan(3π/8)` and `tan(−π/8)`
(`arctanPow_underOne_ne`). So off the integers the exponent reads the angle and not the ratio. It also
leaves the pairs: `1^(1/2) = tan(π/8)` is no pair's ratio (`anglePow_one_half_ne`), and no `y ⊗ y` has the
angle of `1` (`theta_otimes_self_ne_theta_one`). Some halves stay: `ω^(1/2) = 1` (`anglePow_omega_half`).

**The spin cover** (`T/Spin.lean`). Under `⊗` a pair turns and scales, so only the four units are
rotations as they stand. Its square `x ⊗ x` has norm `N²`, which divides out exactly: `rot x` is the matrix
of `(q² − p², 2pq)/N`, rational, orthogonal, with determinant one (`rot_mem_specialOrthogonalGroup`).
`rot (x ⊗ y) = rot x * rot y` for every pair (`rot_otimes`), so rotations compose as pairs and the squaring
can wait until the end. Off `0ω`, two pairs give one rotation exactly when `det x y = 0`
(`rot_eq_rot_iff`): `x` and `-_x` give the same one, the double cover. Every rotation with rational
entries is some `rot x` (`rot_surjective`). Read classically it is the rotation by `2θ` (`rotCos_eq_cos`,
`rotSin_eq_sin`), the only place π enters.

**The winding count** (`T/Winding.lean`). Whether a pair's turn `θ/2π` is below a rational `a/b` is
decided in integers. Walk the `⊗` powers `x, …, x^b` and count the steps whose numerator goes from negative
to non-negative. For a pair in the upper half-plane each step is under a half turn, so none crosses
uncounted, and the count is `⌊b · turn x⌋` (`winding_eq_floor`). So `turn x < a/b` exactly when the count is
below `a` (`turnLt_iff`). Doubling the walk doubles the count, plus one if the half-way power is in the
closed lower half-plane (`winding_double`), so `powWind` finds the count in `O(log b)` products
(`powWind_eq`).

**Dialing a turn** (`T/Dial.lean`). From `(0, ω)`, the mediant replaces whichever end the target is past:
`L' = L ⊕ s·R`, `R' = R ⊕ (1 − s)·L`, with `s` the test's bit. For any target in `(0, 1/4]` the ends stay
neighbours, `det L R = 1` (`det_dial`), and the target stays between them, `turn L < a/b ≤ turn R`
(`dial_bracket`). The width is exact in integers, `sin²(θR − θL) = 1/(N(L)·N(R))` (`sin_sq_dial`), and closes:
`(turn R − turn L)² ≤ 1/(16(n + 1))` after `n` steps (`turn_width_dial`).

**Rational trigonometry** (`T/RationalTrig.lean`). `cosTurn a b n` and `sinTurn a b n` are rationals: dial
half the turn past its quarter turns, turn by `ω` for an odd quarter, and square. They are exactly on the
unit circle (`cosTurn_sq_add_sinTurn_sq`), and within `π/√(n + 1)` of `cos(2π·a/b)` and `sin(2π·a/b)`
(`cosTurn_err`, `sinTurn_err`). A positive multiple `(k·a)/(k·b)` gives the same answer at every depth
(`cosTurn_scale`, `sinTurn_scale`). The computation is integers, floor division and one comparison per step;
π is only in the error statements.

**The mediant from the four seeds** (`T/MediantTree.lean`). The model's last line says every traction
other than `0ω` is reached exactly once by iterated mediant from the four seeds. Inserting `⊕` between
neighbours, starting from `0, ω, _0, -ω` around the circle, first gives `1, _1, -_1, -1`, the table of nine.
Nothing is reached twice (`reach_injective`), and the pairs reached are exactly those with
`gcd(p, q) = 1` (`range_reach`). So the line holds up to the ray: every pair except `0ω` is a positive
multiple of exactly one reached pair (`exists_unique_reached_ray`). The proof runs on `det`: neighbouring
seeds have determinant 1, the mediant preserves it, and going down the tree is Euclid's algorithm.
