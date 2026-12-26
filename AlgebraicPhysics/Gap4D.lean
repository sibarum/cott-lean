import AlgebraicPhysics.Index4D
import AlgebraicPhysics.Gap
import AlgebraicPhysics.Bound12

/-!
# A certificate for the gap of the 4D operator

The columns of a rounded approximate inverse of `H`, each checked on its own with the rows of `H` that `Index4D.lean`'s
certificates already carry. A column is one number, 36 bits an entry (`ent`), so a row sum reads its 17 entries by
shifting, which the kernel does directly.

* `gap_of_columns`: **a column certificate proves the gap**, by `eigen_gap`.
* `gapSignature_of_columns`: with the signature, it gives the gap signature, which `signature_stable` uses.

`Hc` is `2H`, as everywhere in `Index4D.lean`: a gap `g` here is `g/2` for `H`.
-/

open Module ComplexConjugate

namespace AlgebraicPhysics.Gap4D

open Charge12 Lattice12 Index2D Index4D

/-- A real or imaginary part: 18 bits, shifted by `2¹⁷`. -/
def part (c : ℕ) : ℤ := Int.sub (Int.ofNat (Nat.mod c 262144)) 131072

/-- Entry `0` of a packed column, a Gaussian integer. Nothing is assumed of the packing: a wrong number fails the
check. -/
def ent (c : ℕ) : Z12 := ⟨⟨part c, part (Nat.shiftRight c 18)⟩, ⟨0, 0⟩⟩

/-- Entry `m` of a packed column. -/
def col (c m : ℕ) : Z12 := ent (Nat.shiftRight c (36 * m))

/-- A gap-encoded row against a packed column, plus what was there; the four integers are handed to `f`. -/
def walk (f : ℤ → ℤ → ℤ → ℤ → ℕ) (r : List (ℕ × Z12)) : ℕ → ℤ → ℤ → ℤ → ℤ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℤ → ℤ → ℤ → ℤ → ℕ) (fun _ s t u v => f s t u v)
    (fun p _ ih c s t u v =>
      (fun c' => (fun x y => ih c'
        (Int.add s (Int.sub (Int.mul p.2.a.re x) (Int.mul p.2.a.im y)))
        (Int.add t (Int.add (Int.mul p.2.a.re y) (Int.mul p.2.a.im x)))
        (Int.add u (Int.sub (Int.mul p.2.b.re x) (Int.mul p.2.b.im y)))
        (Int.add v (Int.add (Int.mul p.2.b.re y) (Int.mul p.2.b.im x))))
          (part c') (part (Nat.shiftRight c' 18))) (Nat.shiftRight c (Nat.mul 36 p.1))) r

/-- A row against a vector given by its entries. -/
def rowF (r : List (ℕ × Z12)) (x : ℕ → Z12) : Z12 := (r.map fun p => p.2 * x p.1).sum

theorem col_shift (c b g : ℕ) : col (Nat.shiftRight c (36 * b)) g = col c (b + g) := by
  show ent ((c >>> (36 * b)) >>> (36 * g)) = ent (c >>> (36 * (b + g)))
  rw [← Nat.shiftRight_add, Nat.mul_add]

private theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl

theorem walk_eq (f : ℤ → ℤ → ℤ → ℤ → ℕ) (c : ℕ) : ∀ (r : List (ℕ × Z12)) (b : ℕ) (z : Z12),
    walk f r (Nat.shiftRight c (36 * b)) z.a.re z.a.im z.b.re z.b.im =
      (fun w : Z12 => f w.a.re w.a.im w.b.re w.b.im) (z + rowF (toAbs b r) (col c))
  | [], b, z => by simp [walk, rowF, toAbs]
  | p :: t, b, z => by
    have e : Nat.shiftRight (Nat.shiftRight c (36 * b)) (Nat.mul 36 p.1) = Nat.shiftRight c (36 * (b + p.1)) := by
      show (c >>> (36 * b)) >>> (36 * p.1) = c >>> (36 * (b + p.1))
      rw [← Nat.shiftRight_add, Nat.mul_add]
    have ih := walk_eq f c t (b + p.1) (z + p.2 * col c (b + p.1))
    have hs : z + rowF (toAbs b (p :: t)) (col c) =
        z + p.2 * col c (b + p.1) + rowF (toAbs (b + p.1) t) (col c) := by
      simp [toAbs, rowF, add_assoc]
    rw [hs, ← ih, ← e]
    have m1 : p.2 * col c (b + p.1) = ⟨p.2.a * (col c (b + p.1)).a, p.2.b * (col c (b + p.1)).a⟩ := by
      have h0 : (col c (b + p.1)).b = 0 := rfl
      rw [mul_def, h0]; ext <;> simp
    rw [m1]
    show walk f t _ _ _ _ _ = walk f t _ _ _ _ _
    simp only [Lattice12.add_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, col, ← e]
    congr 1 <;> simp only [ent, Int.add_def, Int.mul_def, isub] <;> ring

/-- The size of the first `n` entries. -/
def size (c n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun m ih => Nat.add ih (bd (col c m))) n

theorem size_eq (c : ℕ) : ∀ n, size c n = ∑ m ∈ Finset.range n, bd (col c m)
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← size_eq c n]; rfl

/-- The size of `H x − N eⱼ`, rows counted from `i`. -/
def resid (N : ℤ) (j c : ℕ) (G : List (List (ℕ × Z12))) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun r _ ih i => Nat.add (walk (fun s t u v => bd ⟨⟨s, t⟩, ⟨u, v⟩⟩) r c (bif Nat.beq i j then Int.neg N else 0) 0 0 0)
      (ih (Nat.succ i))) G

theorem resid_eq (N : ℤ) (j c : ℕ) : ∀ (G : List (List (ℕ × Z12))) (i : ℕ), resid N j c G i =
    ∑ m ∈ Finset.range G.length,
      bd ((bif Nat.beq (i + m) j then ⟨⟨-N, 0⟩, 0⟩ else 0) + rowF (toAbs 0 (G.getD m [])) (col c))
  | [], _ => rfl
  | r :: t, i => by
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    have h1 : resid N j c (r :: t) i = walk (fun s t u v => bd ⟨⟨s, t⟩, ⟨u, v⟩⟩) r c
        (bif Nat.beq i j then Int.neg N else 0) 0 0 0 + resid N j c t (i + 1) := rfl
    rw [h1]
    refine congrArg₂ (· + ·) ?_ ((resid_eq N j c t (i + 1)).trans (Finset.sum_congr rfl fun m _ => ?_))
    · have := walk_eq (fun s t u v => bd ⟨⟨s, t⟩, ⟨u, v⟩⟩) c r 0 (bif Nat.beq i j then ⟨⟨-N, 0⟩, 0⟩ else 0)
      rw [Nat.add_zero, List.getD_cons_zero]
      refine Eq.trans ?_ this
      cases Nat.beq i j <;> rfl
    · rw [show i + 1 + m = i + (m + 1) by omega]; rfl

/-- Column `j` of an approximate inverse, checked. -/
def chkCol (n : ℕ) (G : List (List (ℕ × Z12))) (N : ℤ) (δ M c j : ℕ) : Bool :=
  Nat.ble (size c n) M && Nat.ble (resid N j c G 0) δ

variable {L1 L2 L3 L4 : ℕ} [NeZero L1] [NeZero L2] [NeZero L3] [NeZero L4]

theorem dot_herm (U : Fin 4 → Site L1 L2 L3 L4 → ℂ) (u v : Idx L1 L2 L3 L4 → ℂ) :
    dot (Hc U u) v = dot u (Hc U v) := by
  have h := form_herm U u v
  have e : ∀ u v, form U u v = dot u (Hc U v) := fun _ _ => rfl
  rw [e, e] at h
  rw [h, dot, dot, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_conj, mul_comm]

/-- **A column certificate proves the gap**: every eigenvalue `μ` of `2H` has `|μ|·M ≥ 140·10⁶·N − δ`. -/
theorem gap_of_columns (U : Fin 4 → Site L1 L2 L3 L4 → Z12) (G : List (List (ℕ × Z12))) (N δ M : ℕ)
    (hG : ∀ m : Fin (L1 * (L2 * (L3 * L4)) * 4), (toAbs 0 (G.getD m [])).isPerm (rowN U (flatE.symm m)) = true)
    (hlen : G.length = L1 * (L2 * (L3 * L4)) * 4)
    (hX : ∀ j < L1 * (L2 * (L3 * L4)) * 4, ∃ c, chkCol (L1 * (L2 * (L3 * L4)) * 4) G N δ M c j = true)
    {v : Idx L1 L2 L3 L4 → ℂ} (hv : v ≠ 0) {μ : ℂ} (hT : Hc (embU U) v = μ • v) :
    140000000 * (N : ℝ) - δ ≤ ‖μ‖ * M := by
  classical
  choose X hX using fun j : Idx L1 L2 L3 L4 => hX (flatE j) (flatE j).isLt
  have hrow : ∀ (c : ℕ) (k : Idx L1 L2 L3 L4),
      Hop (gauss Motion.gi) U (fun k => col c (flatE k)) k = rowF (toAbs 0 (G.getD (flatE k) [])) (col c) :=
    fun c k => by
    have hp := List.isPerm_iff.1 (hG (flatE k))
    rw [Equiv.symm_apply_apply] at hp
    rw [rowF, (hp.map _).sum_eq]
    simp only [Hop_eq_row, rowN, List.map_map, Function.comp_def]
  have toFlat : ∀ f : ℕ → ℕ, ∑ k : Idx L1 L2 L3 L4, f (flatE k) = ∑ m ∈ Finset.range (L1 * (L2 * (L3 * L4)) * 4), f m :=
    fun f => by rw [Equiv.sum_comp flatE (fun m => f (m : ℕ)), Finset.sum_range]
  have hN : emb ⟨⟨-(N : ℤ), 0⟩, 0⟩ = -(N : ℂ) := by
    simp [emb_apply, GaussianInt.toComplex_def]
  have spec := fun j : Idx L1 L2 L3 L4 => by
    have := hX j
    simp only [chkCol, Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  have hres : ∀ j : Idx L1 L2 L3 L4, ∑ k, ‖Hc (embU U) (fun k => emb (col (X j) (flatE k))) k -
      if k = j then ((N : ℝ) : ℂ) else 0‖ ≤ (δ : ℝ) / 140000000 := fun j => by
    rw [le_div_iff₀ (by norm_num), mul_comm, Finset.mul_sum]
    have h := (spec j).2
    rw [resid_eq, hlen, ← toFlat (fun m => bd ((bif Nat.beq (0 + m) (flatE j) then ⟨⟨-(N : ℤ), 0⟩, 0⟩ else 0) +
      rowF (toAbs 0 (G.getD m [])) (col (X j))))] at h
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_trans (le_of_eq (Nat.cast_sum _ _).symm) (Nat.cast_le.2 h))
    refine le_trans (le_of_eq ?_) (bd_spec _)
    congr 2
    unfold embU
    rw [Hc_emb, hrow, map_add, Nat.zero_add, sub_eq_add_neg, add_comm]
    congr 1
    by_cases hkj : k = j
    · subst hkj; simp [hN]
    · rw [if_neg hkj, show Nat.beq (flatE k) (flatE j) = false from
        Bool.eq_false_iff.2 fun h => hkj (flatE.injective (Fin.ext (Nat.eq_of_beq_eq_true h)))]; simp
  have hsize : ∀ j : Idx L1 L2 L3 L4, ∑ k, ‖(fun k => emb (col (X j) (flatE k))) k‖ ≤ (M : ℝ) / 140000000 :=
    fun j => by
    rw [le_div_iff₀ (by norm_num), mul_comm, Finset.mul_sum]
    have h := (spec j).1
    rw [size_eq, ← toFlat (fun m => bd (col (X j) m))] at h
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_trans (le_of_eq (Nat.cast_sum _ _).symm) (Nat.cast_le.2 h))
    exact bd_spec _
  have := eigen_gap (Hc (embU U)) (dot_herm _) (fun j k => emb (col (X j) (flatE k))) (Nat.cast_nonneg N)
    hres hsize hv hT
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ (by norm_num)] at this
  linarith

/-- The gap signature of the 4D operator, from its signature and its gap. -/
theorem gapSignature_of_gap (U : Fin 4 → Site L1 L2 L3 L4 → ℂ) {g : ℝ} (hg : 0 < g)
    (h : ∀ (μ : ℂ) (v : Idx L1 L2 L3 L4 → ℂ), v ≠ 0 → Hc U v = μ • v → g ≤ ‖μ‖) {p s : ℕ}
    (hs : Signature (form U) p s) : GapSignature (form U) p s g := by
  classical
  exact gapSignature_of_eigen (Hc U) _ (fun _ _ => rfl) (dot_herm _) hg h hs

/-- The two numbers of the signature, from the index. -/
theorem signature_of_index {B : Form (Idx 2 3 2 3)} {Q : ℤ} (h : IndexIs B Q) {p s : ℕ} (hc : p + s = 144)
    (hd : (p : ℤ) - s = 2 * Q) : Signature B p s := by
  obtain ⟨p', s', hs, he⟩ := h
  have h3 : p' + s' = 144 := hs.2.2.trans (by simp [Index4D.Idx, Index4D.Site, Fintype.card_prod, Fintype.card_fin])
  obtain ⟨rfl, rfl⟩ : p' = p ∧ s' = s := by omega
  exact hs

end AlgebraicPhysics.Gap4D
