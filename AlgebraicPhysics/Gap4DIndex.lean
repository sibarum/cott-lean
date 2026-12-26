import AlgebraicPhysics.Gap4DQ1
import AlgebraicPhysics.Gap4DQ11
import AlgebraicPhysics.Gap4DOpp
import AlgebraicPhysics.Gap4DOne

/-!
# The 4D index, with its gap, and near each field

`Index4DIndex.lean` gives the index for four fields on the `2 × 3 × 2 × 3` torus. Here each comes with a gap, so each
index holds for every Hermitian form near enough, not for one field alone.

* `gap_4d`: no eigenvalue of `2H` is nearer to zero than `0.076` with flux in both planes (three fields), or `0.435`
  with flux in one. For `H` itself these are `0.038` and `0.2175`. In floating point the true gaps of `H` are `0.0821`
  and `0.4561`: a bound by row sums loses about half.
* `index_near`: every form differing from one of these by at most `d‖v‖²`, with `d` below its gap, has the same index.

Not proved here: how far a change of the links moves the form. That is what turns `index_near` into a statement about
gauge fields, abelian or not.
-/

namespace AlgebraicPhysics.Gap4D

open Index2D Index4D

/-- **The gaps**, with the signatures they belong to. -/
theorem gap_4d : GapSignature (form (embU (links 2 2 1))) 73 71 (19 / 250) ∧
    GapSignature (form (embU (links 2 2 11))) 73 71 (19 / 250) ∧
    GapSignature (form (embU (links 2 (-2) 1))) 71 73 (19 / 250) ∧
    GapSignature (form (embU (links 0 2 1))) 72 72 (87 / 200) :=
  ⟨Q1.gapSignature, Q11.gapSignature, Opp.gapSignature, One.gapSignature⟩

/-- **The index near a field**: a gap `g` fixes it for every form within `d < g`. -/
theorem index_near {B B' : Form (Idx 2 3 2 3)} {p s : ℕ} {g d : ℝ} {Q : ℤ} (h : GapSignature B p s g) (hd : d < g)
    (hB : ∀ v, |(B' v v).re - (B v v).re| ≤ d * nsq v) (hQ : (p : ℤ) - s = 2 * Q) : IndexIs B' Q :=
  ⟨p, s, signature_stable h hd hB, hQ⟩

end AlgebraicPhysics.Gap4D
