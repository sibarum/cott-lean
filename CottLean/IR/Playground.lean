import CottLean.IR.Explore

/-!
# Playground

Not part of the library: a place to try generators. Run it with

    lake env lean CottLean/IR/Playground.lean

and each `#eval` prints. Terms are built from `int`, `var`, `add`, `mul`, `div`, `pow`, `log`, `frac n d`,
and the named terms `i`, `j`, `k` (`(−1)^(1/2)`, `1^(1/2)`, `0^(1/2)`), `b` (`log_1(−1)`) and `c`
(`0^(1/3)`). A design names its generators; results are printed in those names.
-/

open Cott.IR Cott.IR.Term

/-- The design: `a = (−1)^(1/2)`, `b = log_1(−1)`, `c = 0^(1/3)`. -/
def design : Design := [("a", i), ("b", b), ("c", c)]

-- Every product up to length 2, in the design's names.
#eval table design 2

-- The distinct results up to length 2, `1` included.
#eval (elements design 2).map fun t => toString (named design t)

-- The bases they meet: exponents written `q`, coefficients dropped.
#eval (bases design 2).map fun t => toString (named design t)

-- The same if products commuted: at most 2^(number of bases).
#eval (basesComm design 3).map fun t => toString (named design t)

-- (length, elements, bases, bases if products commuted).
#eval growth design 4

-- Generators sharing a base: `k = 0^(1/2)` and `c = 0^(1/3)`.
#eval table [("k", k), ("c", c)] 2

-- A whole log: every step, with its rule and path.
#eval (simplify (mul (mul i i) i)).2.map fun s => s!"{s.rule} at {s.path}: {s.before} ↦ {s.after}"
