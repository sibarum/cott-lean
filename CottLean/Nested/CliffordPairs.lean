import CottLean.Nested.Bicomplex
import CottLean.T.CliffordPairs

/-!
# Which nested pairs are Clifford algebras

`C(C, C)`, the bicomplex integers `B + A·j`, is a Clifford algebra over ℤ[i], with the one generator `j`
(`CC.toCl_otimes`). Over ℤ it is none, for any form on any module (`gaussian_not_clifford`). The same holds
for every `ℤ[i]`-pair with `ω² = a`, the tessarines (`a = 1`) among them.

The reason is that these rings commute. In a commuting Clifford algebra `2·u·v` is an integer for any two
vectors, so where nothing but `0` is doubled to `0` the products of vectors are integers too, and the whole
algebra is an integer plus a vector. But `i + ω` minus an integer never squares to an integer.

To get a second generator over ℤ, twist the product by the conjugation: with `j·z = conj z·j` the same pairs
are the integer quaternions, Cl(0,2) (`CC.toQuaternion_twist`, `CC.twistEquiv`).
-/

open T CliffordAlgebra

/-- **No pair of Gaussian integers with `ω² = a` is a Clifford algebra over ℤ.** -/
theorem gaussian_not_clifford (a : GaussianInt) {M : Type*} [AddCommGroup M] [Module ℤ M]
    (Q : QuadraticForm ℤ M) : IsEmpty (CliffordAlgebra Q ≃+* QuadraticAlgebra GaussianInt a 0) := by
  refine ⟨fun e => ?_⟩
  have hint (r : ℤ) : e (algebraMap ℤ _ r) = (r : QuadraticAlgebra GaussianInt a 0) := by simp
  -- the product of two vectors is an integer
  have hprod (u v : M) : ∃ n : ℤ, e (ι Q u) * e (ι Q v) = n := by
    have h : e (ι Q u) * e (ι Q v) + e (ι Q v) * e (ι Q u) = (QuadraticMap.polar Q u v : ℤ) := by
      rw [← map_mul e, ← map_mul e, ← map_add e, ι_mul_ι_add_swap, hint]
    rw [mul_comm (e (ι Q v))] at h
    generalize e (ι Q u) * e (ι Q v) = z at h
    refine ⟨z.re.re, ?_⟩
    have h1 := congrArg (fun w => w.re.im) h
    have h2 := congrArg (fun w => w.im.re) h
    have h3 := congrArg (fun w => w.im.im) h
    simp at h1 h2 h3
    ext <;> simp <;> omega
  -- so everything is an integer plus a vector
  have hall (x : CliffordAlgebra Q) : ∃ (n : ℤ) (m : M), e x = n + e (ι Q m) := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => exact ⟨r, 0, by rw [hint]; simp⟩
    | ι m => exact ⟨0, m, by simp⟩
    | add x y hx hy =>
      obtain ⟨n, u, hu⟩ := hx
      obtain ⟨k, v, hv⟩ := hy
      exact ⟨n + k, u + v, by rw [map_add, hu, hv, map_add, map_add]; push_cast; ring⟩
    | mul x y hx hy =>
      obtain ⟨n, u, hu⟩ := hx
      obtain ⟨k, v, hv⟩ := hy
      obtain ⟨l, hl⟩ := hprod u v
      refine ⟨n * k + l, n • v + k • u, ?_⟩
      rw [map_mul, hu, hv, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      linear_combination hl
  obtain ⟨n, m, h⟩ := hall (e.symm ⟨⟨0, 1⟩, 1⟩)
  rw [RingEquiv.apply_symm_apply] at h
  have hsq : e (ι Q m) * e (ι Q m) = (Q m : ℤ) := by rw [← map_mul, ι_sq_scalar, hint]
  rw [← sub_eq_iff_eq_add'.mpr h] at hsq
  have := congrArg (fun w => w.im.im) hsq
  simp at this

namespace CC

/-- `B + A·j` as an element of the Clifford algebra over ℤ[i] on one generator, `j² = −1`. -/
def toCl : CC ≃ CliffordAlgebra (lineForm (-1 : GaussianInt)) :=
  toQuad.trans (lineEquiv (-1 : GaussianInt)).symm.toEquiv

theorem toCl_eq (x : CC) : toCl x = (lineEquiv (-1 : GaussianInt)).symm (toQuad x) := rfl

theorem toCl_oplus (x y : CC) : toCl (oplus x y) = toCl x + toCl y := by
  simp only [toCl_eq, toQuad_oplus, map_add]

/-- **`C(C, C)` is a Clifford algebra over ℤ[i]**, with one generator. -/
theorem toCl_otimes (x y : CC) : toCl (otimes x y) = toCl x * toCl y := by
  simp only [toCl_eq, toQuad_otimes, map_mul]

theorem toCl_j : toCl ⟨1, 0⟩ = ι (lineForm (-1 : GaussianInt)) 1 := by
  rw [toCl_eq, ← lineEquiv_symm_omega]; rfl

/-- And none over ℤ. -/
theorem not_clifford {M : Type*} [AddCommGroup M] [Module ℤ M] (Q : QuadraticForm ℤ M) :
    ¬ ∃ f : CliffordAlgebra Q → CC, Function.Bijective f ∧
      (∀ x y, f (x + y) = oplus (f x) (f y)) ∧ ∀ x y, f (x * y) = otimes (f x) (f y) := by
  rintro ⟨f, hf, ha, hm⟩
  exact (gaussian_not_clifford (-1) Q).false
    { (Equiv.ofBijective f hf).trans toQuad with
      map_mul' := fun x y => (congrArg toQuad (hm x y)).trans (toQuad_otimes _ _)
      map_add' := fun x y => (congrArg toQuad (ha x y)).trans (toQuad_oplus _ _) }

/-! ## The twisted product -/

/-- The product with `j² = −1` and `j·z = conj z·j`. -/
def twist (x y : CC) : CC := ⟨x.q * y.p + x.p * star y.q, x.q * y.q - x.p * star y.p⟩

/-- The pair `B + A·j` as a quaternion. -/
def toQuaternion : CC ≃ QuaternionAlgebra ℤ (-1) 0 (-1) where
  toFun x := ⟨x.q.re, x.q.im, x.p.re, x.p.im⟩
  invFun z := ⟨⟨z.imJ, z.imK⟩, ⟨z.re, z.imI⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toQuaternion_oplus (x y : CC) :
    toQuaternion (oplus x y) = toQuaternion x + toQuaternion y := by
  ext <;> simp [toQuaternion, oplus]

theorem toQuaternion_twist (x y : CC) :
    toQuaternion (twist x y) = toQuaternion x * toQuaternion y := by
  ext <;> simp [toQuaternion, twist] <;> ring

/-- **The twisted pairs are Cl(0,2)**, with the inner `i` and the outer `j` as generators. -/
def twistEquiv : CC ≃ CliffordAlgebra (CliffordAlgebraQuaternion.Q (-1 : ℤ) (-1)) :=
  toQuaternion.trans CliffordAlgebraQuaternion.equiv.symm.toEquiv

theorem twistEquiv_oplus (x y : CC) : twistEquiv (oplus x y) = twistEquiv x + twistEquiv y := by
  change CliffordAlgebraQuaternion.equiv.symm (toQuaternion (oplus x y)) = _
  rw [toQuaternion_oplus, map_add]; rfl

theorem twistEquiv_twist (x y : CC) : twistEquiv (twist x y) = twistEquiv x * twistEquiv y := by
  change CliffordAlgebraQuaternion.equiv.symm (toQuaternion (twist x y)) = _
  rw [toQuaternion_twist, map_mul]; rfl

/-- The two generators anticommute: `j·i = −(i·j)`. -/
theorem twist_anticomm :
    oplus (twist ⟨0, gi⟩ ⟨1, 0⟩) (twist ⟨1, 0⟩ ⟨0, gi⟩) = ⟨0, 0⟩ := by decide

end CC
