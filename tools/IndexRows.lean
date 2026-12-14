/-
The rows of `H = γ⁵D_W` for the 4D index certificates (`AlgebraicPhysics/Index4D{Q1,Q11,Opp,One}.lean`): each row
sorted by column and stored as gaps between columns, the form `rows_ok` checks. Not part of any library; run it with
`lake env lean tools/IndexRows.lean`, which writes `<name>_rows.lean` into the current directory. The vectors come
from `certgen/Tri4.java` in lattice-exact.
-/
import AlgebraicPhysics.Index4D
open AlgebraicPhysics Charge12 Lattice12 AlgebraicPhysics.Index4D
def zs (z : Z12) : String := s!"⟨⟨{z.a.re},{z.a.im}⟩,⟨{z.b.re},{z.b.im}⟩⟩"
def ins (p : ℕ × Z12) : List (ℕ × Z12) → List (ℕ × Z12)
  | [] => [p] | q :: t => if p.1 ≤ q.1 then p :: q :: t else q :: ins p t
def srt : List (ℕ × Z12) → List (ℕ × Z12) | [] => [] | p :: t => ins p (srt t)
def gaps : ℕ → List (ℕ × Z12) → List (ℕ × Z12) | _, [] => [] | b, p :: t => (p.1 - b, p.2) :: gaps p.1 t
def rowsText (nm : String) (U : Fin 4 → Site 2 3 2 3 → Z12) : String :=
  s!"def {nm}_rows : List (List (ℕ × Z12)) := [\n" ++ ",\n".intercalate ((List.finRange 144).map fun m =>
    " [" ++ ",".intercalate ((gaps 0 (srt (rowN U (flatE.symm m)))).map fun p => s!"({p.1},{zs p.2})") ++ "]") ++ "]\n"
def out := ""
#eval do
  IO.FS.writeFile (out ++ "q1_rows.lean") (rowsText "q1" (links 2 2 1))
  IO.FS.writeFile (out ++ "q11_rows.lean") (rowsText "q11" (links 2 2 11))
  IO.FS.writeFile (out ++ "opp_rows.lean") (rowsText "opp" (links 2 (-2) 1))
  IO.FS.writeFile (out ++ "one_rows.lean") (rowsText "one" (links 0 2 1))
