import CottLean.IR.Explore

/-!
# Playground

Not part of the library: a place to try generators. Run it with

    lake env lean CottLean/IR/Playground.lean

and each `#eval` prints. Terms are built from `int`, `var`, `add`, `mul`, `div`, `pow`, `log`, `frac n d`,
and the named generators `i`, `j`, `k` (`(−1)^(1/2)`, `1^(1/2)`, `0^(1/2)`), `b` (`log_1(−1)`) and `c`
(`0^(1/3)`).
-/

open Cott.IR Cott.IR.Term

/-- `1^(b/2)`: the square root of `−1` that `b` gives, which is not `i`. -/
def a' : Term := pow (int 1) (div b (int 2))

-- One generator at a time.
#eval table [i] 4
#eval table [c] 4
#eval table [a'] 2

-- The three from the design: `a = (−1)^(1/2)`, `b = log_1(−1)`, `c = 0^(1/3)`.
-- `b` is an exponent, so it enters as the power it makes.
#eval (spanning [i, a', c] 2).map toString

-- A whole log: every step, with its rule and path.
#eval (simplify (mul (mul i i) i)).2.map fun s => s!"{s.rule} at {s.path}: {s.before} ↦ {s.after}"
