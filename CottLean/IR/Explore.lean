import CottLean.IR.Powers

/-!
# Exploring an algebra from its generators

A **design** names generators: `[("a", (−1)^(1/2)), ("c", 0^(1/3))]`. Any term can be one: a power, a
logarithm, a variable. Multiply them in every order up to a length, simplify each product, and read the
results.

## Elements and bases

Every power of every base is already a term, whether or not a generator names it, so the distinct
products are not the algebra's basis: there are always more of them at the next length. What a design
fixes is which **bases** its products meet. A power `x^e` is the base `x` with `e` as a coordinate, by
the same-base law `x^p · x^q = x^(p+q)`, so `c`, `c²` and `c³` are one basis element, `0^q`, at three
exponents. Integers are coefficients: `−1` is `1` scaled.

* `elements d n`: the distinct simplified products of up to `n` generators, and `1`.
* `bases d n`: their **skeletons**, the bases each product meets in order, with exponents written `q`
  and integer coefficients dropped. Nothing commutes, so `0^q·(−1)^q` and `(−1)^q·0^q` are two.
* `basesComm d n`: the skeletons if products commuted, each base once. With `m` bases there are at
  most `2^m`. A factor that is not a power, such as `b = log_1(−1)`, has no exponent to add, so
  `b`, `b·b`, `b·b·b` stay apart even then.
* `growth d n`: for each length up to `n`, how many elements, bases and commuting bases.

## Results in the generators

`named d t` writes a result back in the design's names: a power of a generator's base becomes that
generator to a whole power when its exponent is a whole multiple, so with `k = 0^(1/2)`, `2·0^1` reads
`2·k^2`. When several generators share a base it uses the fewest factors: with `k` and `c = 0^(1/3)`,
`0^1` is `k^2`, not `c^3`, and `0^(5/6)` is `k·c`. `k^2` means `k·k` here; it is how a result is shown,
not a term to evaluate, since a power node would read through a logarithm of `k`'s value.

`Playground.lean` (not part of the library) prints tables; run it with
`lake env lean CottLean/IR/Playground.lean`.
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

/-- Named generators. -/
abbrev Design := List (String × Term)

/-! ## Writing a result in the generators -/

/-- Every way to choose a count for each of `k` generators, with the counts adding to at most `b`. -/
def counts : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, b => (List.range (b + 1)).flatMap fun m => (counts k (b - m)).map (m :: ·)

/-- The product of `name^m` over the chosen counts, left to right, leaving out the zero counts. -/
def spellCounts (names : List String) (ms : List ℕ) : Option Term :=
  match (names.zip ms).filterMap fun (s, m) =>
      if m = 0 then none else some (if m = 1 then var s else pow (var s) (int m)) with
  | [] => none
  | f :: fs => some (fs.foldl mul f)

/-- The generators that are powers of `x` with a numeral exponent, and that exponent. -/
def gensOn (d : Design) (x : Term) : List (String × ℚ) :=
  d.filterMap fun (s, g) => match g with
    | pow y p => if y = x then (ratio p).map fun (n, m) => (s, (n : ℚ) / m) else none
    | _ => none

/-- `x^e` with a numeral `e`, as a product of whole powers of the generators on `x`, with the fewest
factors (at most twelve). -/
def spellRat (d : Design) (x : Term) (e : ℚ) : Option Term :=
  let gs := gensOn d x
  let fits := (counts gs.length 12).filter fun ms =>
    ms.sum > 0 && ((ms.zip gs).map fun (m, (_, p)) => (m : ℚ) * p).sum == e
  let best := fits.foldl (fun acc ms => match acc with
    | none => some ms
    | some b => if ms.sum < b.sum then some ms else acc) none
  best >>= spellCounts (gs.map (·.1))

/-- `x^e` in the generators: a generator itself, a whole multiple of a generator's exponent, or a
numeral exponent made of the generators on `x`. -/
def spellPow (d : Design) (x e : Term) : Option Term :=
  match d.find? (·.2 == pow x e) with
  | some (s, _) => some (var s)
  | none =>
    let multiple := match e with
      | mul (int m) e' => (d.find? (·.2 == pow x e')).bind fun (s, _) =>
          if m > 1 then some (pow (var s) (int m)) else none
      | _ => none
    multiple <|> ((ratio e).bind fun (n, m) => spellRat d x ((n : ℚ) / m))

/-- A result written in the design's names. For reading only: `k^2` stands for `k·k`. -/
def named (d : Design) (t : Term) : Term :=
  match d.find? (·.2 == t) with
  | some (s, _) => var s
  | none => match t with
    | add a b => add (named d a) (named d b)
    | mul a b => mul (named d a) (named d b)
    | div a b => div (named d a) (named d b)
    | pow x e => (spellPow d x e).getD (pow (named d x) (named d e))
    | log x y => log (named d x) (named d y)
    | app f a => app f (named d a)
    | t => t

/-! ## Skeletons: the bases a product meets -/

/-- The exponent placeholder in a skeleton. -/
def exponent : Term := var "q"

/-- The factors of a product, each power as its base, integer coefficients left out. -/
def factors : Term → List Term
  | mul a b => factors a ++ factors b
  | int _ => []
  | pow x _ => [pow x exponent]
  | t => [t]

/-- Is this factor a power, written as its base? -/
def isPower : Term → Bool
  | pow _ e => e == exponent
  | _ => false

/-- Two neighbouring powers on the same base are one: `x^p · x^q = x^(p+q)`. Other factors, such as a
logarithm, have no exponent to add, so `b·b` stays two. -/
def mergeNeighbours : List Term → List Term
  | a :: b :: rest =>
    if a = b && isPower a then mergeNeighbours (b :: rest) else a :: mergeNeighbours (b :: rest)
  | l => l

/-- The product of a list of factors, `1` for none. -/
def ofFactors : List Term → Term
  | [] => int 1
  | f :: fs => fs.foldl mul f

/-- The bases a product meets, in order. -/
def skeleton (t : Term) : Term := ofFactors (mergeNeighbours (factors t))

/-- The bases a product meets if products commute: sorted, so each base's powers meet and merge. -/
def skeletonComm (t : Term) : Term :=
  ofFactors (mergeNeighbours ((factors t).mergeSort fun a b => decide (a.toString ≤ b.toString)))

/-! ## What a design spans -/

/-- The distinct simplified products of up to `n` generators, and `1`. -/
def elements (d : Design) (n : ℕ) : List Term :=
  (int 1 :: spanning (d.map (·.2)) n).eraseDups

/-- The distinct skeletons, in order. -/
def bases (d : Design) (n : ℕ) : List Term := ((elements d n).map skeleton).eraseDups

/-- The distinct skeletons if products commuted. -/
def basesComm (d : Design) (n : ℕ) : List Term := ((elements d n).map skeletonComm).eraseDups

/-- For each length `1` to `n`: `(length, elements, bases, bases if products commuted)`. -/
def growth (d : Design) (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).map fun m =>
    (m + 1, (elements d (m + 1)).length, (bases d (m + 1)).length, (basesComm d (m + 1)).length)

/-- `word ↦ simplified`, one line per word, in the design's names. -/
def table (d : Design) (n : ℕ) : List String :=
  (words (d.map (·.2)) n).map fun w => s!"{named d w}  ↦  {named d (simplify w).1}"

/-! ## Checks -/

-- `i` alone comes back to itself: `i, −1, −i, 1` at every length from 4 on, the units of the
-- Gaussian integers.
#guard spanning [i] 6 == [i, int (-1), mul (int (-1)) i, int 1]

-- `0^(1/3)` gives a new zero order at each length, `0^1` included, since `0^1` is not `0`…
#guard spanning [c] 4 ==
  [c, pow (int 0) (frac 2 3), pow (int 0) (int 1), pow (int 0) (frac 4 3)]

-- …and they are all one base, `0^q`, written in `c`.
#guard bases [("c", c)] 6 == [int 1, pow (int 0) exponent]
#guard (elements [("c", c)] 4).map (named [("c", c)]) ==
  [int 1, var "c", pow (var "c") (int 2), pow (var "c") (int 3), pow (var "c") (int 4)]

-- With `k = 0^(1/2)`, `2·k·k` reads `2·k^2`, not `2·0^1`.
#guard named [("k", k)] (simplify (mul (int 2) (mul k k))).1 == mul (int 2) (pow (var "k") (int 2))

-- Two generators on one base: the fewest factors.
#guard named [("k", k), ("c", c)] (pow (int 0) (int 1)) == pow (var "k") (int 2)
#guard named [("k", k), ("c", c)] (pow (int 0) (frac 5 6)) == mul (var "k") (var "c")

-- `i` and `c`: products never stop being new, and neither do their bases while nothing commutes;
-- if products commuted, two bases would give 2² = 4.
#guard (growth [("i", i), ("c", c)] 4).map (·.2.2.2) == [3, 4, 4, 4]

-- `b = log_1(−1)` is not a power: `b·b` is a new skeleton, commuting or not.
#guard (basesComm [("b", b)] 3).length == 4

end Cott.IR
