import CottLean.IR.Powers

/-!
# Exploring an algebra from its generators

Pick generators (any terms: powers, logarithms, variables), multiply them in every order up to a length,
and simplify each product. What is left, without repeats, is the algebra's spanning set up to that
length: the "remaining basis elements".

* `words gens n`: every product of `1` to `n` generators, nested to the left, in every order.
* `spanning gens n`: their simplified forms, without repeats, in order of first appearance.
* `table gens n`: one line per word, `word ↦ simplified`, for printing.

Nothing commutes unless a pass says so: `a·c` and `c·a` are two elements. `Playground.lean` (not part of
the library) prints tables; run it with `lake env lean CottLean/IR/Playground.lean`.
-/

set_option linter.hashCommand false

namespace Cott.IR

open Term

/-- Every product of `1` to `n` generators, nested to the left, in every order. -/
def words (gens : List Term) : ℕ → List Term
  | 0 => []
  | n + 1 => gens ++ (words gens n).flatMap fun w => gens.map (mul w)

/-- The simplified products, without repeats. -/
def spanning (gens : List Term) (n : ℕ) : List Term :=
  ((words gens n).map fun w => (simplify w).1).eraseDups

/-- `word ↦ simplified`, one line per word. -/
def table (gens : List Term) (n : ℕ) : List String :=
  (words gens n).map fun w => s!"{w}  ↦  {(simplify w).1}"

-- `i` alone spans `i, −1, (−1)·i, 1` up to length 4: the units of the Gaussian integers, derived.
#guard spanning [i] 4 == [i, int (-1), mul (int (-1)) i, int 1]

-- `0^(1/3)` never closes: each power is a new zero order, and `0^1` is not `0`.
#guard spanning [c] 4 ==
  [c, pow (int 0) (frac 2 3), pow (int 0) (int 1), pow (int 0) (frac 4 3)]

-- `i` and `c` up to length 2: six elements, with `i·c` and `c·i` apart.
#guard (spanning [i, c] 2).length == 6

end Cott.IR
