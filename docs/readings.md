# The pair and its readings

Part of the [cott-lean documentation](../README.md#documentation).

Here the pair is real, `(p, q) ∈ ℝ²`, so that `bᵖ` and `log_b p` make sense. On the integers `C` is `toC`
(`C_toC`). The difference is `D = q − p`, the sign `⊚` multiplies. Every relation comes from one fact:
`(S, D)` is the pair `⊗ T(1,1)`, traction's `1`, an eighth of a turn scaled by `√2` (`pairOtimes_one`). As
points, `C(S, D) = (1 + i)·C` and `D + iS = (1 + i)·C` (`C_sum_diff`, `sum_diff_eq`). Then `exp` and `log`
exchange `+` with `*`.

The theorems are in three files. `T/Unquotiented.lean` has `C`, `D`, `S`, `Q` and `P`, and states nothing
with π. `T/LogPair.lean` has `L`. `T/Radians.lean` is the bridge: it converts `L` back to the point and to
radians, and holds everything stated with π.

**Exact: `C` is equivalent to `(D, S)`.** In `T/Unquotiented.lean`.

| relation | holds | Lean |
|---|---|---|
| `C = ((1 − i)/2)(D + iS)` | always | `C_eq` |
| `D + iS = (1 + i)·C` | always | `sum_diff_eq` |
| `C(S, D) = (1 + i)·C(p, q)` | always | `C_sum_diff` |
| `P = (S² − D²)/4` | always | `P_eq` |
| `C² = S·D + 2i·P` | always | `C_sq` |
| `Q(eᵖ, e^q) = e^(−D)` | always | `Q_exp` |
| `P(eᵖ, e^q) = e^S` | always | `P_exp` |
| `D(log p, log q) = −log Q` | `p, q > 0` | `D_log` |
| `S(log p, log q) = log P` | `p, q > 0` | `S_log` |

**Direction only, as a line.** `Q` and `D/S` do not change when the pair is scaled by any `t ≠ 0`, the half
turn `t = −1` among them (`Q_smul`, `DS_smul`). `D/S = (1 − Q)/(1 + Q)` needs `q ≠ 0` (`DS_eq_Q`,
`DS_eq_Q_fails`).

**The logarithm as a pair.** In `T/LogPair.lean`. `L_b(p,q) = (log_b N, turn)`, with `N = p² + q²` the
squared norm, so no square root is taken.

| relation | holds | Lean |
|---|---|---|
| `N(x ⊗ y) = N(x)·N(y)` | always | `N_pairOtimes` |
| `log_b N(x ⊗ y) = log_b N(x) + log_b N(y)` | off the origin, any `b` | `logScale_pairOtimes` |
| `turn(x ⊗ y) = turn(x) + turn(y)` | modulo `1`, off the origin | `turn_pairOtimes` |
| `L(x ⊗ y) = L(x) + L(y)` | the turn modulo `1`, off the origin | `L_pairOtimes` |
| `turn(t·p, t·q) = turn(p, q)` | `t > 0` | `turn_smul` |
| equal turns exactly when one pair is a positive multiple of the other | off the origin | `turn_eq_turn_iff` |
| `turn = T.turn` | integer pairs | `turn_toT` |
| `turn < a/b` decided by the winding count, in integers | integer pairs in the upper half-plane | `turnLt_iff_turn` |
| `log_c N = log_b N · log_c b`, the turn unchanged | `log b ≠ 0` | `logScale_change_base` |
| `Q(bᵖ, b^q) = b^(−D)`, `P(bᵖ, b^q) = b^S` | `b > 0` | `Q_rpow`, `P_rpow` |
| `D(log_b p, log_b q) = −log_b Q`, `S(log_b p, log_b q) = log_b P` | `p, q > 0` | `D_logb`, `S_logb` |

The turn keeps the ray, which `Q` and `D/S` lose. Lean's circle is built from π, so `turn` is defined as
`arg C / 2π`; that definition is the only π in the file, and no statement there mentions it.

**The bridge to radians.** In `T/Radians.lean`. `1^t` is the rotation by `t` whole turns, and the scale and
the turn give the point back in any base.

| relation | holds | Lean |
|---|---|---|
| `1^(s + t) = 1^s · 1^t`, `1^(t + 1) = 1^t` | always | `oneTurn_add`, `oneTurn_add_one` |
| `1^1 = 1`, `1^(1/2) = −1`, `1^(1/4) = i` | always | `oneTurn_one`, `oneTurn_half`, `oneTurn_quarter` |
| `C = b^(½·log_b N) · 1^turn` | `b > 0`, `b ≠ 1`, off the origin | `C_eq_logScale_turn` |
| `Lrad = ½·log_e N + 2π·turn·i` | always | `Lrad_eq` |
| `A = 2π·turn` | always | `A_eq_turn` |

So `(−1)^t = 1^(t/2)` and `i^t = 1^(t/4)`. `Lrad = log(q + i·p)` is Lean's complex logarithm: the pair `L` in
base `e`, with the turn measured in radians. `A = arg C` is the angle in radians. The rest is stated with
them.

| relation | holds | Lean |
|---|---|---|
| `C = e^Lrad` | off the origin | `exp_Lrad` |
| `log(D + iS) = Lrad + ½·log 2 + iπ/4` | exactly when `arg C ≤ 3π/4`; modulo `2πi` off the origin; fails at `C = −1` | `log_sum_diff_iff`, `exp_log_sum_diff`, `log_sum_diff_ne` |
| `Q = tan A = tan(Im Lrad)` | every pair, the origin included | `Q_eq_tan_A`, `Q_eq_tan_im_Lrad` |
| `D/S = tan(π/4 − A)` | off the origin | `DS_eq_tan_A`, `DS_eq_tan_fails` |
| `A = Im Lrad` | every pair | `A_eq_im_Lrad` |
| `A = θ` | integer pairs | `A_theta` |
| `A(t·p, t·q) = A(p, q)`, and `A(−p, −q) ≠ A(p, q)` | `t > 0`; off the origin | `A_smul`, `A_neg` |
| `A` equal exactly when one pair is a positive multiple of the other | off the origin | `A_eq_A_iff` |
| `A(x ⊗ y) = A(x) + A(y)` | modulo `2π`, off the origin | `A_pairOtimes` |
| `S² + D² = 2·e^(2 Re Lrad)` | off the origin | `scale_eq`, `scale_fails` |
| `C = \|C\|·e^(iA)`, and `C = e^(Re Lrad)·e^(iA)` | always; off the origin | `C_eq_polar`, `C_eq_scale_angle` |

The logarithm of the turn `1 + i` is the one relation that needs a branch. Adding `π/4` takes an argument
above `3π/4` out of the principal range, so it holds exactly only on the rest of the plane. A pair `L` with
its turn kept modulo `1` has no branch.

**A base is held by its units, and `log_b` is defined for every base.** In `T/Bases.lean`.
`log_b z = log z / log b`, so a base enters only through its own logarithm: a scale unit `log N_b` and a
turn unit `turn b`, each a ratio kept unreduced. Then `log_b z = (log N_z ÷ scale unit, turn z ÷ turn unit)`,
with traction's division of ratios `(a : b) ÷ (c : d) = (a·d : b·c)` (`rdiv`), which is defined for every
divisor.

| base | scale unit | turn unit | `log_b z` | Lean |
|---|---|---|---|---|
| `1`, a full turn | `0 : 1` | `1 : 1` | scale over `0`; the turn itself | `logBase_one` |
| `1`, the identity | `0 : 1` | `0 : 1` | both over `0` | `logBase_unit` |
| `−1` | `0 : 1` | `1/2 : 1` | scale over `0`; the turn in half turns | `logBase_negOne`, `Q_logBase_negOne` |
| `i` | `0 : 1` | `1/4 : 1` | scale over `0`; the turn in quarter turns | `logBase_i`, `Q_logBase_i` |
| `0` | `−1 : 0` | `0 : 0` | scale `0 : −1`; turn `0 : 0` | `logBase_zero` |
| `ω`, as a ratio | `1 : 0` | `0 : 0` | scale `0 : 1`; turn `0 : 0` | `logBase_omega` |
| a point `q + i·p` | `log N : 1` | `turn : 1` | the ratios of the logarithms | `Q_logBase_ofPoint` |

The named values are bases. Traction's `0 = T(0,1)` is the point `1` and gives the identity base, `_0 = T(0,−1)`
gives `−1`, and `ω = T(1,0)` read as a point gives `i` (`ofPoint_zero_one`, `ofPoint_zero_negOne`,
`ofPoint_one_zero`). The full-turn `1` is no point's base, since a point's turn is at most a half
(`ofPoint_ne_one`): its value cannot say which `1` it is, and only the unreduced units can. `ω` read as a
ratio is not `ω` read as a point (`omega_ne_ofPoint_one_zero`).

Raised to `x`, a base scales both units by `x`: the magnitude `e^(x·s/2)` and the rotation `1^(x·t)`
(`basePow`, in `T/BasePowers.lean`). `1` as a full turn gives `1^x`, `−1` gives `1^(x/2)`, `i` gives `1^(x/4)`,
and `1` as the identity gives `1` (`basePow_one`, `basePow_negOne`, `basePow_i`, `basePow_unit`). For every base
`b^(x + y) = b^x · b^y` (`basePow_add`), and a point's base raised to `1` is the point (`basePow_ofPoint_one`).

**`0^(p/q)`.** The value is `Z(1, (p, q))`, the exponent pair unquotiented (`T.ZeroScale.zeroPow`, in [zero.md](zero.md) under
`Z`). The rules here are a reading of it: on the axes they are its direction quotient's values, and off them a
rotation. `zeroPow` in `T/Bases.lean` states James's rules as written, as the pair `L` of the result:

- `p` and `q` both non-zero: a rotation of zero magnitude, scale `−1 : 0` and turn `p : q` turns;
- `p = 0`: `1` when `q > 0` and `−1` when `q < 0`;
- `q = 0`: `−1` when `p > 0` and `1` when `p < 0`;
- `p = q = 0`: no rule, `none`.

So `0^(1/0) = −1`, `0^(0/1) = 1`, and `0^(1/1)` is the zero-magnitude rotation by one turn (`zeroPow_one_zero`,
`zeroPow_zero_one`, `zeroPow_one_one`, `zeroPow_zero_zero`). On the axes the orientation is the sign of
`D = q − p` (`zeroPow_axis_iff`). Multiplying values adds their `L` coordinatewise with fraction `+` (`Lmul`),
and exponents add with fraction `+`. The exponent law, stated and not ruled on:

| | | Lean |
|---|---|---|
| `0^0 · 0^ω = 0^(0 + ω)`, both `−1` | holds | `zeroPow_axis_hom` |
| `0^1 · 0^ω` keeps a zero magnitude, while `0^(1 + ω) = 0^ω = −1` | fails | `zeroPow_hom_fails` |
| `0^ω · 0^ω` is the full-turn `1`, unreduced, and `ω + ω = 0ω` has no rule | the law would ask `0^(0/0)` to be the full-turn `1` | `zeroPow_omega_sq`, `zeroPow_omega_add_omega` |
| `(−1)·(−1)` is the full-turn `1`, not the identity | while turns are unreduced | `Lr_negOne_sq` |

**Each reading has its own embedding of a number.** Each is a section of its reading
(`C_embC`, …, `P_embP`), and each carries some of the number's arithmetic into the pairs:

| embedding | reads `n` under | carries | fails | Lean |
|---|---|---|---|---|
| `(0, n)` | `C`, `D` and `S` | `+` to `⊕`, `×` to `⊗` and to `⊚` | | `embC_add`, `embC_mul`, `embC_mul_split`, `embD_mul`, `S_embC`, `D_embC` |
| `(0, eⁿ)` | `Lrad` | `+` to `⊗` and to `*` | `×` | `Lrad_embL`, `embL_add`, `embL_add_times`, `embL_mul_fails` |
| `(n, 0)` | `S` | `+` to `⊕` | `×` to `⊚` | `embS_add`, `embS_mul_fails` |
| `(n, 1)` | `Q`, and `P` | `+` to fraction `+`, `×` to `*` | `+` to `⊕` | `embQ_add`, `embQ_mul`, `embQ_oplus_fails`, `P_embQ` |
| `(1, n)` | `P` | `×` to `*` | `+` to `⊕` | `embP_mul`, `embP_add_fails` |

On ℤ, `(0, n)` is the complex reading's integers and `(n, 1)` the ratio reading's (`embC_complexInt`,
`embQ_ratioInt`); [Two readings](tower.md#two-readings-and-the-inverse-one-level-up) shows they share only `0`. `D`'s
embedding is `C`'s (`embD_eq_embC`), and `S`'s own embedding is repaired by it: on the `q`-axis `⊚` and `⊗`
agree, so it carries `×`. `(n, 1)` is the only embedding with a true quotient that carries `×` to `*`
(`embQ_unique`). Under Lean's `x / 0 = 0` it is not, since `n ↦ (n³, n²)` also works
(`embQ_unique_fails`).

## Each reading is an algebra on the pairs

`T/PairAlgebras.lean`. For each reading `R`, the operations on pairs that `R` turns into `+` and `×`. Read
through `toPair`, each operation of `T` is the real pair operation of the same name (`toPair_oplus`,
`toPair_otimes`, `toPair_splitTimes`, `toPair_times`, `toPair_plus`).

| reading | `+` on pairs | `×` on pairs | the algebra | Lean |
|---|---|---|---|---|
| `C` | `⊕` | `⊗` | ℂ, since `C` loses nothing | `C_add`, `C_pairOtimes`, `C_injective` |
| `D`, `S` | `⊕` | `⊚` | ℝ × ℝ in the coordinates `(S, D)` | `D_add`, `S_add`, `D_pairSplit`, `S_pairSplit`, `SD_injective` |
| `Q` | `+` | `*` | a wheel: `*` distributes over `+` only up to the scale `z.q` | `Q_pairPlus`, `Q_pairTimes`, `pairPlus_pairTimes`, `pairPlus_pairTimes_ne` |
| `P` | none that is homogeneous | `*` | needs a layer | `P_pairTimes`, `no_homogeneous_P_add`, `oplus_P_add_fails` |
| `L` | `⊗`, the turn modulo `1` | none flat | needs a layer | `L_pairOtimes`, `logScale_pairOtimes`, `turn_pairOtimes` |
| `1/Q` | `∥` | `*` | `+` on `Q` through the reciprocal | `reciprocal_par` |

`Q_pairPlus` needs both denominators non-zero. `P` has no flat addition because of degrees: every bilinear
operation is homogeneous in its left argument (`pairPlus_homogeneous`, `pairOtimes_homogeneous`,
`pairSplit_homogeneous`, `pairTimes_homogeneous`), so scaling that argument by `t` scales `P` of the result
by `t²`, while `P x + P y` scales only its first term. `P(eᵖ, e^q) = e^S` puts `P`'s `×` one layer down, as
`S`'s `+` on the exponents.

**Converting between algebras.** `toSD`, the conversion `(p, q) ↦ (S, D)`, is `⊗ T(1,1)` and invertible
(`toSD_apply`). It carries `⊕` exactly (`toSD_add`), and `⊗` only up to the residue `T(1,1)`
(`toSD_pairOtimes`). It does not carry `⊗` to `⊚` (`toSD_not_split`), and no conversion can: `⊚` has zero
divisors on the light lines, `(1, 1) ⊚ (−1, 1) = (0, 0)` (`pairSplit_light`), so no bijection fixing `0`
takes `⊗` to `⊚` (`no_otimes_to_split`). ℂ and ℝ × ℝ are different rings on the same pairs. What a
conversion always does is carry a product across, `g⁻¹(g x · g y)` (`carry`), and the result keeps the
product's laws (`carry_comm`, `carry_assoc`, `carry_add`). `⊚` carried back through `toSD` is
`(p, q) · (r, s) = (−2pr, 2qs)` in the original coordinates (`carry_split_eq`), a third algebra on the same
pairs.

## Coherence and interference of the embeddings

`T/Coherence.lean`. An embedding is coherent with a reading when that reading, too, reads `n` back. `C`, `S`
and `D` are linear, so a reading multiplies an embedding along a line, `n ↦ n·v`, by one constant: the
embedding's phase under that reading (`C_lin`, `S_lin`, `D_lin`). Against `C`'s embedding `(0, n)`, `S`'s
embedding `(n, 0)` is in phase under `S`, in antiphase under `D` (`D(n, 0) = −n`), and in quadrature under
`C` (`C(n, 0) = n·i`) (`S_embS`, `D_embS`, `C_embS`). Under `⊕` the readings superpose (`C_superpose`,
`S_superpose`, `D_superpose`), so `embC n ⊕ embS n = (n, n)` reads `S = 2n` and `D = 0`
(`interfere_embC_embS`).

| statement | Lean |
|---|---|
| the only line coherent with `C` is `(0, 1)` | `coherent_C_iff` |
| the only line coherent with `S` and `D` together is `(0, 1)`, so coherence with `C` is coherence with both | `coherent_S_D_iff`, `coherent_C_iff_S_D` |
| `S` reads `0` exactly on the light line `p = −q`, and `D` on `p = q`: the zero divisors of `⊚` | `S_eq_zero_iff`, `D_eq_zero_iff` |
| two lines coherent with one of `S` or `D` differ by a pair on that reading's light line | `S_sub_of_coherent`, `D_sub_of_coherent` |
| for `n > 0`, `(n^α, n^β)` reads `Q = n^(α−β)` and `P = n^(α+β)`, and only `(n, 1)` is coherent with both | `Q_powEmb`, `P_powEmb`, `coherent_Q_P_iff` |
| `P`'s embedding is in antiphase under `Q`: `Q(1, n) = n⁻¹` | `Q_embP` |
| `embQ n * embP n = (n, n)`, reading `Q = 1` and `P = n²` | `interfere_embQ_embP` |
| the additive and multiplicative interference meet on one pair: `embC n ⊕ embS n = embQ n * embP n` | `diagonal_meet` |
| `embL n = (0, eⁿ)` is coherent with `L` in base `e²`, and reads `2n` in base `e` | `L_embL`, `L_e_embL` |

So each reading's total cancellation happens on a light line, and the additive and multiplicative pictures
cancel on the same diagonal `(n, n)`: an eighth of a turn, read `0` by `D` and `1` by `Q`.

## Interference between the additive and multiplicative embeddings

`T/Interference.lean`. Each multiplicative embedding is an additive one displaced by the other's `1`:
`embQ n = embS n ⊕ embC 1` and `embP n = embC n ⊕ embS 1` (`embQ_eq_add`, `embP_eq_add`). So the linear
readings see them with a constant bias, `S(n, 1) = n + 1`, `D(n, 1) = 1 − n`, `C(n, 1) = 1 + n·i` and the
mirror images for `embP`. The other way, `P` annihilates both axes, which are exactly its null set
(`P_eq_zero_iff`).

| statement | Lean |
|---|---|
| `⊕` with an additive embedding translates along a multiplicative one: `embS m ⊕ embQ n = embQ (m + n)` | `embS_add_embQ`, `embC_add_embP` |
| `*` with a multiplicative embedding scales an additive one or leaves it: `embS m * embQ n = embS (m·n)`, `embC m * embQ n = embC m` | `embS_times_embQ`, `embC_times_embP`, `embC_times_embQ`, `embS_times_embP` |
| crossed, `embC m ⊕ embQ n = (n, 1 + m)`: `Q` reads `n/(1 + m)` and `P` reads `n·(1 + m)` | `embC_add_embQ`, `embS_add_embP` |
| at `m = −1` the bias cancels and the pair falls onto `S`'s axis | `embC_neg_one_add_embQ` |
| in the exponents `C`'s `m` adds `log(1 + m)` to `P`, not `m` | `log_P_embC_add_embQ` |
| the interference `δ(m) = m − log(1 + m)` has `0 ≤ δ(m) ≤ m²/(1 + m)` for `m > −1`, and is `0` only at `m = 0` | `interference_nonneg`, `interference_le`, `interference_eq_zero_iff` |
| `embC m ⊗ embL n` reads `(n + log|m|, 0)` in base `e²` for `m > 0`, and `(n + log|m|, 1/2)` for `m < 0` | `L_embC_otimes_embL_pos`, `L_embC_otimes_embL_neg` |

So the interference vanishes to first order and grows as `m²`, and diverges only at the total cancellation
`m = −1`. Under `⊗`, an additive embedding's magnitude shifts `L`'s scale and its sign becomes half a turn.

## The hidden channels of Q and D

`T/Channels.lean`. A reading keeps one number of the two in a pair, so it has a hidden channel: what can
change without changing the reading. `Q`'s is a coefficient, `6/2 = 2·(3/1)` (`Q_scaleBy`). `D`'s is an
offset along the diagonal, `(695, 700) = (0, 5) + 695·(1, 1)` (`D_shiftBy`, `eq_shiftBy_D`).

| statement | Lean |
|---|---|
| the coefficient acts on `D` as a coefficient, `D(k·x) = k·D(x)` | `D_scaleBy`, `S_scaleBy` |
| the offset acts on `Q` as `(p + t)/(q + t)`, which is not a function of `Q`: `3/1` and `6/2` shift by `1` to `2` and `7/3` | `Q_shiftBy`, `shiftBy_not_function_of_Q` |
| on `k·v`, `Q` sees only the offset per unit of coefficient, `t/k` | `shiftBy_scaleBy`, `Q_shiftBy_scaleBy` |
| `(695, 700)` is `(0, 1)` scaled by `5` and shifted by `695`, so `t/k = 139` and `Q = 139/140` | `example_695_700` |
| scaling after a shift is a larger shift after scaling, and they commute only when `t = 0` or `k = 1`: the `ax + b` group | `scaleBy_shiftBy`, `shiftBy_scaleBy_comm_iff` |
| a coefficient moves only `L`'s scale, by `log_b k²`, and a positive one keeps the turn | `logScale_scaleBy`, `turn_scaleBy` |
| the offset moves the turn, and as it grows every turn tends to `1/8`, the diagonal's | `shiftBy_moves_turn`, `tendsto_turn_shiftBy` |

So the coefficient is a pure channel, scale alone, and not a winding number: `6/2` adds no turn. The
offset is mixed: it moves both the scale and the turn, and `Q` sees it only against the coefficient.
