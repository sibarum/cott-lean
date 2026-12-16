import CliffordMachine.Hilbert

/-!
# The naive simulator without leaving `ℤ[i]`

`Hilbert.lean` keeps all `2^n` amplitudes as complex numbers and divides at every measurement: Born's rule is
`len2 (collapse a c ψ) / len2 ψ`, a real number. Both the field and the division are avoidable.

`Matrices.lean` already defers one quotient: a gate is an exact matrix over the Gaussian integers
(`Gate.mat`) with its scale kept beside it as a natural number (`Gate.scale`), and the factor `1/√2` enters
only in `Gate.matC`. This file defers the other one. The state is a vector of Gaussian integers (`IState`),
a gate multiplies by `Gate.mat`, a measurement erases amplitudes (`icollapse`), and a probability is a
**pair of natural numbers that is never divided** (`iborn`). Nothing is reduced: the pair `(1, 2)` is the
value, not `1/2`.

| statement | Lean |
|---|---|
| The amplitudes of the ℂ simulator are the integral ones, scaled | `collapsed_eq` |
| The scale is one natural number, the product of the gates' squared scales | `escale` |
| Born's rule is the ratio of the two coordinates of `iborn` | `born_toState`, `born_eq_iborn` |
| So is the tableau machine's probability | `machine_eq_iborn` |

`born` is `noncomputable`; `iborn` is not, and the `#eval`s at the end run a Bell pair to show it. They are
printed, not proved: `decide` does not close them, the kernel refusing to reduce a sum over `Fin n → ZMod 2`.
Nothing here rests on them, every theorem above being about every circuit.

What this does *not* do is move the boundary of the gate set. `t_not_pauli` is not about scale: with the
quotient deferred, `T X T†` is the integral matrix `X + Y` with scale `2`, a perfectly good value here. What
has no row rule is a *sum of two* Pauli strings, which is a statement about rank and not about normalization.
-/

namespace CliffordMachine

open Finset Matrix Sum

variable {n : ℕ}

/-! ## Integral states -/

/-- A state with no scale: one Gaussian integer per bit string. -/
abbrev IState (n : ℕ) := (Fin n → ZMod 2) → GaussianInt

/-- The same vector read over `ℂ`. -/
def IState.toState (v : IState n) : State n := fun b => cx (v b)

/-- The squared modulus of a Gaussian integer, as a natural number: `re² + im²`, no square root. -/
def inorm (z : GaussianInt) : ℕ := z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs

/-- The squared length of an integral state, a natural number. -/
def ilen2 (v : IState n) : ℕ := ∑ b, inorm (v b)

/-- What is left after qubit `a` read `c`, over `ℤ[i]`. -/
def icollapse (a : Fin n) (c : ZMod 2) (v : IState n) : IState n := fun b => if b a = c then v b else 0

/-- `|0…0⟩` with integer amplitudes. -/
def iket0 : IState n := Pi.single 0 1

/-- The squared modulus, back in `ℤ`: the natural number loses nothing. -/
theorem inorm_cast (z : GaussianInt) : ((inorm z : ℕ) : ℤ) = z.re * z.re + z.im * z.im := by
  simp [inorm]

theorem normSq_cx (z : GaussianInt) : Complex.normSq (cx z) = (inorm z : ℝ) := by
  have h : cx z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := GaussianInt.toComplex_def' z.re z.im
  have hz : ((inorm z : ℕ) : ℝ) = (z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * (z.im : ℝ) := by
    exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) (inorm_cast z)
  rw [Complex.normSq_apply, h, hz]
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem ilen2_toState (v : IState n) : len2 v.toState = (ilen2 v : ℝ) := by
  rw [len2, ilen2, Nat.cast_sum]
  exact sum_congr rfl fun b _ => normSq_cx (v b)

theorem toState_icollapse (a : Fin n) (c : ZMod 2) (v : IState n) :
    (icollapse a c v).toState = collapse a c v.toState := by
  funext b
  simp only [IState.toState, icollapse, collapse]
  split_ifs
  · rfl
  · exact map_zero cx

/-- An integral matrix moves an integral state, and the reading over `ℂ` is the same. -/
theorem toState_mulVec (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) GaussianInt) (v : IState n) :
    IState.toState (M *ᵥ v) = M.map cx *ᵥ v.toState := by
  funext b
  change cx (∑ j, M b j * v j) = ∑ j, cx (M b j) * cx (v j)
  rw [map_sum]
  exact sum_congr rfl fun j _ => map_mul cx _ _

theorem toState_iket0 : (iket0 : IState n).toState = ket0 := by
  funext b
  simp only [IState.toState, iket0, ket0]
  by_cases h : b = 0
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- Every gate has a positive scale, so its factor is invertible. -/
theorem sqrt_scale_ne_zero (G : Gate n) : ((Real.sqrt G.scale : ℂ))⁻¹ ≠ 0 := by
  have hs : (0 : ℝ) < G.scale := by cases G <;> norm_num [Gate.scale]
  exact inv_ne_zero (by simpa using (Real.sqrt_pos.2 hs).ne')

/-! ## The probability as an unreduced pair -/

/-- **Born's rule without division**: the numerator and the denominator, kept apart. The gate case multiplies
by the integer matrix, and the measurement case multiplies the two coordinates separately, so nothing is ever
reduced and no real number appears. -/
def iborn : Circuit n → IState n → List (ZMod 2) → ℕ × ℕ
  | .done, _, s => if s = [] then (1, 1) else (0, 1)
  | .gate G C, v, s => iborn C (G.mat *ᵥ v) s
  | .measure _ _, _, [] => (0, 1)
  | .measure a C, v, c :: s =>
    (ilen2 (icollapse a c v) * (iborn (C c) (icollapse a c v) s).1,
      ilen2 v * (iborn (C c) (icollapse a c v) s).2)

/-- **The pair is Born's rule**: the real probability is the first coordinate over the second, for every
circuit and every integral state. The division is applied once, at the end, and lands in `ℝ`. -/
theorem born_toState (C : Circuit n) (v : IState n) (s : List (ZMod 2)) :
    born C v.toState s = ((iborn C v s).1 : ℝ) / ((iborn C v s).2 : ℝ) := by
  induction C generalizing v s with
  | done => by_cases h : s = [] <;> simp [born, iborn, h]
  | gate G C ih =>
    rw [born, Gate.matC, Matrix.smul_mulVec, born_smul C (sqrt_scale_ne_zero G),
      ← toState_mulVec, ih, iborn]
  | measure a C ih =>
    cases s with
    | nil => simp [born, iborn]
    | cons c s =>
      rw [born, ← toState_icollapse, ilen2_toState, ilen2_toState, ih, iborn]
      push_cast
      rw [div_mul_div_comm]

/-- **The naive simulator is integral**: from `|0…0⟩` the probability of any list of outcomes is a ratio of
two natural numbers, computed without leaving `ℤ[i]`. -/
theorem born_eq_iborn (C : Circuit n) (s : List (ZMod 2)) :
    born C ket0 s = ((iborn C iket0 s).1 : ℝ) / ((iborn C iket0 s).2 : ℝ) := by
  rw [← toState_iket0, born_toState]

/-- And so is the tableau machine's probability, through `born_eq_machine`. -/
theorem machine_eq_iborn (C : Circuit n) (s : List (ZMod 2)) :
    machine C init s = ((iborn C iket0 s).1 : ℝ) / ((iborn C iket0 s).2 : ℝ) := by
  rw [← born_eq_machine, born_eq_iborn]

/-! ## The state, with the scale kept as a separate number -/

/-- The scale of a run: the product of the squared scales of the gates it actually reaches, `2` for each `H`.
The vector of amplitudes is the integral vector divided by `√escale`. Like `collapsed`, it stops when the
outcomes run out. -/
def escale : List (Op n) → List (ZMod 2) → ℕ
  | [], _ => 1
  | .gate G :: l, s => G.scale * escale l s
  | .measure _ _ :: _, [] => 1
  | .measure _ _ :: l, _ :: s => escale l s

/-- The integral simulator's vector after a fixed circuit that printed the outcomes `s`. -/
def icollapsed : List (Op n) → IState n → List (ZMod 2) → IState n
  | [], v, _ => v
  | .gate G :: l, v, s => icollapsed l (G.mat *ᵥ v) s
  | .measure _ _ :: _, v, [] => v
  | .measure a _ :: l, v, c :: s => icollapsed l (icollapse a c v) s

theorem collapsed_smul (l : List (Op n)) (z : ℂ) (ψ : State n) (s : List (ZMod 2)) :
    collapsed l (z • ψ) s = z • collapsed l ψ s := by
  induction l generalizing ψ s with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | gate G => rw [collapsed, collapsed, Matrix.mulVec_smul, ih]
    | measure a d =>
      cases s with
      | nil => rfl
      | cons c s =>
        have hc : collapse a c (z • ψ) = z • collapse a c ψ := by funext b; simp [collapse]
        rw [collapsed, collapsed, hc, ih]

/-- **The amplitudes are integers and one scale**: the ℂ simulator's vector is the integral vector divided by
`√escale`, which for a circuit with `h` Hadamards is `√2^h`. Nothing but that one number is lost by working
over `ℤ[i]`, and no measurement sees it (`born_smul`). -/
theorem collapsed_eq (l : List (Op n)) (v : IState n) (s : List (ZMod 2)) :
    collapsed l v.toState s = ((Real.sqrt (escale l s) : ℂ))⁻¹ • (icollapsed l v s).toState := by
  induction l generalizing v s with
  | nil => rw [collapsed, icollapsed, escale, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one,
      one_smul]
  | cons o l ih =>
    cases o with
    | gate G =>
      have hG : (0 : ℝ) ≤ G.scale := Nat.cast_nonneg _
      rw [collapsed, Gate.matC, Matrix.smul_mulVec, collapsed_smul, ← toState_mulVec, ih, icollapsed,
        escale, smul_smul, ← mul_inv]
      congr 2
      rw [Nat.cast_mul, Real.sqrt_mul hG, Complex.ofReal_mul]
    | measure a d =>
      cases s with
      | nil => rw [collapsed, icollapsed, escale, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one,
          one_smul]
      | cons c s => rw [collapsed, ← toState_icollapse, ih, icollapsed, escale]

/-! ## Carried out by the kernel -/

/-- A Bell pair, measured twice: `H` on qubit `0`, `CNOT`, then both qubits read. -/
def bellCircuit : Circuit 2 :=
  .gate (.H 0) (.gate (.CNOT 0 1 (by decide)) (.measure 0 fun _ => .measure 1 fun _ => .done))

-- The four outcomes, evaluated. These run: `born` could not, being `noncomputable`.
#eval iborn bellCircuit iket0 [0, 0]
#eval iborn bellCircuit iket0 [1, 1]
#eval iborn bellCircuit iket0 [0, 1]
#eval iborn bellCircuit iket0 [1, 0]

end CliffordMachine
