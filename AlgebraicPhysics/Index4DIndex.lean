import AlgebraicPhysics.Index4DQ1
import AlgebraicPhysics.Index4DQ11
import AlgebraicPhysics.Index4DOpp

/-!
# The overlap index in a 4D gauge field, exactly

On the `2 × 3 × 2 × 3` torus with `ℤ[ζ₁₂]` links, the background `links 2 2` has plaquette `ζ²` (60°) on every square
of the planes (1, 2) and (3, 4), six squares each: one flux quantum in each plane, `Q₁₂ = Q₃₄ = 1`, and the other
four planes flat (`plaq_same`). By the overlap index theorem (cited, as in `Index2D.lean`) the index is half the
signature of `H = γ⁵D_W`. Here that signature is certified in the kernel, 144 dimensions, from the certificates in
`Index4DQ1.lean`, `Index4DQ11.lean` and `Index4DOpp.lean`:

* a field of charge 1 has index `1 = Q₁₂·Q₃₄`;
* a field of charge `−1` (as `11`), which sees `ζ⁻²` in both planes (`plaq_charge11`), has index `+1`: the 4D index
  goes as `q²·Q₁₂Q₃₄`, the shape of the 4D abelian anomaly, not as `q`;
* with the flux in the plane (3, 4) reversed (`plaq_opp`), `Q₁₂·Q₃₄ = −1`, and the index is `−1`.

Charge 2 sees 120° a square, beyond where the index holds on a lattice this coarse (numerically 0); charge `−3`
needs finer phases than `Z12`. Flux in one plane only, index 0, has no certificate in the order used here.
-/

namespace AlgebraicPhysics.Index4D

/-- **The 4D index, exactly**: `q²·Q₁₂·Q₃₄` for `q = ±1`, and the sign of `Q₁₂·Q₃₄` follows the flux. -/
theorem index_4d : IndexIs (form (embU (links 2 2 1))) 1 ∧ IndexIs (form (embU (links 2 2 11))) 1 ∧
    IndexIs (form (embU (links 2 (-2) 1))) (-1) :=
  ⟨Q1.index, Q11.index, Opp.index⟩

end AlgebraicPhysics.Index4D
