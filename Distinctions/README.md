# Distinctions

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

For a short, readable account of the main results, see [Arithmetic from one pair](docs/arithmetic-from-one-pair.md).
Ideas still to be tested are in [Hypotheses](docs/hypotheses.md), and what to do next is in the
[Backlog](docs/backlog.md).

## Question

How much structure comes from drawing distinctions alone? The object is a graph of binary partitions with no
values on it. Values, and the names of the operations, belong to a perspective, and defining a perspective
collapses distinctions: different nodes may look the same. Everything starts from one distinction whose two
sides cancel whichever way they are read, `a + b = void` and `a * b = unit`. The experiment asks what that pair forces, and what
ordinary arithmetic adds to it.

## Status

Last change 2026-12-28. Everything under *Proved* is in the Lean files.

### The definitions (`Graph.lean`)

| informal | Lean |
|---|---|
| `partition(x) = {a, b}` | `Graph.part`: opened, way unknown |
| `split` and `polarize`, each the one the other is not | `Op`, `Op.other` |
| `{a, b} & {c, d} = x`, one node opened both ways | `Graph.link` |
| a perspective | a `Labelled` graph that is `Consistent` with a `Reading` |
| collapsing a perspective back to the bare graph | `Labelled.forget` |
| `+` undoes `split`, `*` undoes `polarize` | `Reading.join` |
| void and unit | `Reading.neutral` of each operation |

A `Reading` assumes that each operation is commutative and has a neutral value. It does **not** assume
associativity, distributivity, `a * void = void`, or any other link between the operations.

### The core (`Core.lean`)

One relation, `Closes A a b s p`: the pair `{a, b}` closes to `s` by `+` and to `p` by `*`. It has no inputs or
outputs. There are three moves, by which places are known: **close** (from both sides), **complete** (from one closing
and one side) and **open** (from both closings). A move counts only if its answer is settled, so completing `{0, ?}`
to `0` by `*` gives nothing. `Reach` is what a set of moves arrives at from void and unit. Proved, with values in a
field, of characteristic zero from the third row on:

| moves allowed | exactly what is reached |
|---|---|
| close | the natural numbers (`reach_close`) |
| and complete by `+` | the integers (`reach_complete_split`) |
| and complete by `*` | the rationals (`reach_settled`) |
| and open | what arithmetic and square roots give, where the roots exist in the field (`reach_all`) |

* **Fractions come only from completing by `*`.** Without it everything reached is integral, and `1/2` never is
  (`reach_integral`, `half_not_reached`).
* **Opening settles the pair but not which side is which** (`opening_settled`).
* The foundation is a pair of different sides closing to void and unit (`valuePair_iff_closes`). In the complex
  numbers, `i` is one opening away (`reach_I`).
* Every fraction built from graphs is reached by closing and completing (`fraction_reached`). None of them squares to
  `2` (`fraction_no_sqrt_two`), and among the real numbers opening reaches one that does (`reach_sqrt_two`).
* Both operations are given here. The moves say what `+` and `*` reach, not where `*` comes from.

### A node for `^` (`PowerNode.lean`)

`Raises a b x`: the base `a`, raised to the count `b`, closes to `x`. The sides are not alike, so completing is two moves,
**root** and **log**. Values are real and the base is positive. Proved:

* Each has one answer (`root_settled`, `log_settled`), but for a count of `0` and a base of `1` (`zero_count`, `one_base`).
* **Every root and every logarithm is reached** (`Climb.root_nat`, `Climb.logb`), the cube root of `2` among them
  (`cube_root_two`).
* **Opening comes free**: among real numbers, the sides of a pair are reached from its two closings by completing alone
  (`Climb.sides`).
* `x * (x * x) = y` and `x ^ 3 = y` allow the same values (`cube_iff`).
* Order and grouping both matter (`no_order`, `no_grouping`).

Not covered: negative and complex bases, where a root has several answers. Not every equation in one unknown is reached
(`x⁵ - x - 1 = 0` has no answer in roots, which is known; with logarithms too, nothing is claimed).

### A value and what cancelled (`Residue.lean`)

`7/7` is the value `1` with the residue `7`. Whole numbers above and below, and nothing below is `0`. Proved:

* **Nothing is lost**: fractions as written are values with residues, one to one (`Quot.kept`), and so are differences of
  counting numbers as written (`Diff.kept`).
* Values combine as numbers do. **Residues multiply for `×` and add for `+` one level down, with whatever newly cancels**
  (`Quot.residue_mul`, `Quot.residue_add`, `Diff.residue_add`).
* **A product can be undone** from its value, its residue and one side that is not `0` (`Quot.undo`).
* **`^` carries one level to the other.** `n^(a - b) = n^a / n^b` takes the value `v` to `n^v` and the residue `r` to `n^r`
  (`power_value`, `power_residue`). So `n^(k - k)` is `1` with the residue `n^k` (`power_nothing`).
* `x * 0` keeps `x` when the `0` is written `1 - 1`, and loses it when nothing cancelled in the `0` (`Diff.times_nothing`,
  `Diff.times_bare`). `1^n` keeps nothing of `n` (`one_pow_forgets`).

`1/0` and `0/0` are not covered here. Zeros that are counted are, in the next section.

### `0` raised to `0/0` (`ZeroPower.lean`)

Proved:

* **How it broke before.** If a count takes in whatever is added to it, and `^` turns adding into multiplying, then that power is
  `0` or every power is `1` (`swallowed`). No whole count does that (`no_count_swallows`): here `0/0` is a place where anything fits.
* **As bare pairs, a base of `0` forgets.** `0 ^ (2 - 1)` and `0 ^ (1 - 2)` are both `0/0`, and anything fits (`bare_open`).
* **Counting the zeros that were multiplied repairs it.** A number as written is `n * 0 ^ k`. Pairs of those are values with residues,
  one to one (`kept`), and the count of a power can be read back as it was written (`power_kept`, `zeroPow_injective`).
* **`0/0` with counted zeros is an ordinary count**: six zeros over three is `2` (`zeros_over_zeros`), so `0 ^ (0/0)` is
  `0 ^ 2` there (`six_over_three`).
* **The count of zeros is a memory and not a number.** No reading that takes `0 ^ 1` to `0` keeps products (`not_a_number`), and
  reading a number off early forgets (`read_early`). While no count is below `0`, numbers may be read at any time (`fits_mul`).

Not covered: counts that are not whole, and a bare `0` below with nothing counted. Adding is next.

### In a value, `x - x` erases (`Erasing.lean`)

A number is written as a difference in which nothing cancels. When a cancelling is carried out, a zero that counts takes its
place, so `x - x` becomes `x * zero`. What is kept is a list, by how many zeros were multiplied. Here all of a zero is residue: its
value is `0`. Proved:

* **Every law of `+` and `*` holds, and values never disagree**, whether zeros are counted or written out (`value_unfold`).
  `(x - x) + 5` has the value `5`, with the `x` beside it (`erased_and_five`).
* **Adding can be undone** (`add_undo`), and so can multiplying by a zero that counts (`zero_undo`).
* **`2 = 1` does not come back** (`two_ne_one`): the zero that counts has no inverse (`zero_no_inverse`).
* **Carrying a cancelling out keeps more than writing it down.** As written, `7 * (1 - 1)` and `-7 * (1 - 1)` are both `7 - 7`
  (`written_forgets`), and `(x - x) * (y - y)` is `2xy - 2xy`, as if from one zero (`two_zeros_written`). Counted, the sign stays and
  two zeros stay two (`two_zeros_kept`).
* **So a counted zero must not be called equal to `1 - 1`**: then two are twice one again (`if_equal`), and an inverse would
  make it `2` (`if_inverse`). A cancelling goes one way.
* The list is needed: one zero with `x` and two with `y` are no single term (`needs_a_list`).

Fractions of these, and the order of cancelling, are next.

### Fractions that remember (`Memory.lean`)

A **memory** is a value and its residue together: amounts in a field, by how many zeros are multiplied into each, and zeros may be
below. `*` and `/` are the ordinary ones. `+` is `close`: amounts add level by level, values that cancel leave what cancelled on one zero, and
zeros that cancel stay where they are. Proved:

* **A residue never changes a value** (`close_value`, `mul_value`). `7 - 7` is `0` with `7` on one zero (`erase`), and multiplying by a
  number goes through (`close_scale`).
* **The identity comes back exactly**: `0 - 0` is `0`, and `2·0 - 2·0` is `2·0` (`zeros_stay`).
* **Closing can be undone** from one side unless zeros cancelled (`close_undo`), and the value always can (`close_undo_value`). *The price of
  `0 - 0 = 0`:* `(0 + 0) - 0` is `0` too, so those two cannot be told apart afterwards (`zeros_merge`).
* With no zeros below, closing never leaves nothing (`close_ne_nothing`).
* **By `*`, there and back is exact** (`there_and_back`), and `21` zeros over `7` zeros was `3` (`zeros_over_zeros`). By `+` the value comes
  back, with a mark of each `0` passed on the way (`plus_and_back`).
* **An unordered pair** `{x, -x}` keeps `x` up to its sign (`erase_other_way`), and that is exactly what its other closing says
  (`pair_remembers`).
* **Grouping changes what is remembered**, and not the value (`grouping_matters`). So `close` is not associative.
* **Below zero, what cancels is gone**, or `(5/0 + 3) - 5/0` would not be `3` (`past_a_pole`). There cancelling forgets (`below_forgets`).

Not covered: what the root of a memory is, so nothing here is about opening a pair.

### The ledger with memories (`LedgerMemory.lean`)

`Residues` in `cott-ledger` reads each line as a memory, with `t - s` as `t + (-s)`. Proved:

* **The values are the ordinary ones** (`fits_value`): where nothing has zeros below, they fit every line as the ledger reads it.
* **`x - x` keeps the value of `x`**, whatever else `x` remembers (`less_itself`), so for values but `0`, `x - x` and `y - y` tell `x` from `y`
  (`less_itself_tells`). Read as "what and `x` make `x`" it is a bare `0` and keeps nothing (`completion_forgets`).
* **A typed `0` is one zero**, `0 ^ 1`, as `1` is `0 ^ 0` (`zero_pow_eq`), and is what `1 - 1` comes to (`one_less_one`). So `0 + 0` is `2 * 0`
  (`zero_add_zero`), `x * 0` is `x - x` (`times_zero`), and multiplying by any typed number can be undone (`times_typed_undo`). `0` and `2 * 0`
  are not the same, only their values are (`zero_ne_two_zeros`). `0 - 0` is `0` (`zero_less_zero`).

Not covered: opened pairs, and lines that rest on something with zeros below.

### Ones that count (`Ones.lean`)

`1 * 1` is `0^(0 + 0)`, which is `0^(2 * 0)`: one `1` more. A value is kept by how many ones are in each amount, and has at least one. Proved:

* **Dividing takes ones out one at a time, and the last stays** (`takes_eq`), since `1/1` is `1`. So `1/1^n` is `1` (`one_over_ones`), and no count
  falls below one (`takes_pos`).
* **What a division did not find is owed** (`over`). `1/1^2` owes a one and still stands as `1` (`over_stands`, `owing_lands`), `1/1` owes nothing
  (`over_self`), and `1/(1/1^2)` is `1^2` (`over_owing`). So dividing can be undone (`over_paid`), but for one pair: `1/1` and `1^2/1` are the same, as
  `1/1 = 1` needs (`over_same`).
* **Multiplying can be undone** (`times_undo`), but for a pair where a debt is paid to the last one (`times_same`).
* **On zeros counts are plain whole numbers.** A typed `0` has no ones and neither has `1 - 1`, so times `0` and over `0` is where it began
  (`through_zero`), and nothing is mixed up there (`on_zeros_undo`, `on_zeros_paid`). `x * 0` then has a one that `x - x` has not: one amount, two memories.
* **`1^m - 1^n` is `0^(m/n)`**, always on some zeros (`lands_pos`), and exactly `0` when the counts are the same (`lands_self`). Either count is known from
  the other and where it lands (`lands_left`, `lands_right`). With each step finished first, `1/1^2 - 1` is `0` (`finished_example`).
* Swapping the sides turns the count over (`lands_swap`), so it is not the opposite, and one `1` more on both sides moves it (`lands_moves`).
* Neither adding nor dividing by ones disturbs values (`total_add`, `total_takes`, `total_over`).

Not covered: ones and zeros in one memory. `Residues` has them together, and there it is tested and not proved that values are the ordinary ones.

### The ledger (`Ledger.lean`)

A book of entries kept as written, as in `cott-ledger`. Each line says how a value is asked for: a whole number, a closing, a completion, a number
acting on a value, a side of an opened pair, or an unknown with its definition. An answer is every value that fits the lines it
rests on (`Possible`), in any commutative ring. Proved:

* **An answer depends only on what it rests on** (`possible_local`). So a contradiction stays where it is: with `x = x + 1` beside `2 + 3`,
  no values fit the whole book, nothing fits `x`, and `2 + 3` is `5` and only `5` (`contradiction_stays`).
* **Growing only rules things out** (`grows_rules_out`). Writing a line and defining an unknown are the same move, filling a blank. Where
  an answer rests on no blank it is for good (`grows_same`).
* **Exchanging the two sides of an opened pair changes no answer**, however much rests on them (`swap_same`), since the names of lines carry
  nothing (`possible_rename`). Where nothing else mentions the pair, one book answers alike for both sides (`either_side`).
* **Only division, opening and unknowns can go wrong.** A book of whole numbers, closings and subtraction, each line mentioning only earlier
  ones, has exactly one set of values (`plain_fits`).
* The entries arithmetic leaves out: `x - x` reads as `0` (`sub_self_reads`), nothing fits `1/0` (`one_over_zero`), and
  `0/0` rules nothing out (`zero_over_zero`).
* `x = -1/x` has no real value, and its complex values are exactly `i` and `-i` (`turned_reads`). `√2 * √3` against a separate `√6` is the same or
  opposite (`same_or_opposite`).

Not covered: roots as powers, and whether the Java finds every answer. This says what the right answer is.

### Opening never contradicts anything (`Opened.lean`)

`plain_fits` leaves three ways for a book to go wrong: division, opening and unknowns. If new numbers are allowed, opening is not one. Proved:

* **A new pair can be opened in any book that fits, over any numbers, and disturbs nothing** (`opened_fits`). Every other line keeps its value,
  lines that differed still differ, and neither new side is a value there was. The pair goes on two lines that nothing mentions yet.
* **The new pair says no more than its two closings** (`says_no_more`). What is the same for it is the same for every pair that closes that way.
* **Any number can be opened, each resting on others** (`all_fits`). In the complex numbers, or any others where every equation has an answer, a book
  always fits if it has no division and no powers, and its lines rest on earlier ones. It can go on for ever.
* **What is left no numbers repair**: `1/0` and `x = x + 1` (`never_repaired`). Division fails only by `0`, and there only if something is divided
  (`division_iff`).
* A pair was there already exactly when `s² - 4p` is a square (`sides_iff`). Otherwise it has to be new.

### Keeping a loop of any degree (`Kept.lean`)

An unknown defined by lines that mention it is a loop. Follow it round and it says what `x` comes back as. What is *missing* is that, less `x`: a
polynomial, `x^5 - x - 1` for `x = x^5 - 1`. `cott-ledger` keeps such a loop up to degree two. Proved, for one loop at a time, of sums, products,
subtraction and whole powers:

* **A loop can be read** (`loop_reads`), and what is read is all there is to know about it (`determined`).
* **A loop of any degree can be kept, and disturbs nothing** (`loop_kept`), over any numbers, if the number in front of the highest power can be
  undone. Every other line keeps its value, lines that differed still differ, and from degree two on `x` is none of the old values. In what comes out `1` is
  not `0`, so the next loop can be kept on top of it.
* **Two lines are the same exactly when what is missing divides their difference** (`same_iff`). That is one division with remainder, and nothing is
  solved.
* **What is kept says no more than the loop** (`kept_least`).
* **Over the fractions, or any field that has them, there are three cases** (`loop_cases`). Nothing is missing, and `x` can be anything. A number is
  missing, as in `x = x + 1`, and nothing fits in any larger numbers either. Or the loop can be kept.
* **Dividing by what a loop makes** works exactly when what the side shares with the loop is in the total too (`divides_iff`). It can be
  undone when it shares nothing (`undone_iff`). So a loop that comes apart into factors makes values that are not `0` and cannot be divided by.

`x = x^5 - 1` is worked through (`fifth_kept`).

Not covered: an opened pair inside the loop, unknowns defined through each other, and which real number a kept value is. For the last, `zeros` gives
each root a box (`Finding.lean`). Division inside the loop is next.

### Loops with division in them (`Divided.lean`)

In `x = 1 - 1/x^4` the loop divides by what it is asking for. Each line is then a fraction in `x`. A fit is *sound* if everything the loop divides by
can be undone. In a field any other fit asks for `0/0` somewhere (`sound_or_zero_over_zero`). Proved, over the fractions or any field that has
them, for a loop of sums, products, differences, divisions and whole powers:

* **Two polynomials say where it fits** (`sound_iff`): what is missing has to be `0`, and the *bar*, all that must not be `0`, has to be one that can be
  undone.
* **Take out of what is missing all it shares with the bar** (`strip`). Common divisors do that, and nothing is factored.
* **Then every single loop has an answer** (`divided_cases`).
  1. Nothing is missing, and `x` can be anything at which the bar is not `0`.
  2. Nothing fits soundly, in any larger numbers either.
  3. What is left can be kept. It disturbs nothing, is new from degree two on, and maps onto every sound fit, so it says no more than the loop.

`x = 1/(1/(2 * x))` is the warning (`turnedOver_nothing`): cleared of divisions it gives `x = 0`, and that divides by `0` inside, so nothing fits.

Not covered: powers below `0`, which can be written as divisions, and what a loop comes to at `0/0`.

### Unknowns defined through each other (`Mutual.lean`)

`x = y + 1` with `y = x * x` is two loops that go through each other. Follow every definition round, and each says what its unknown comes back as, a
polynomial in all of them. What is missing is that, less the unknown. Proved, for any number of unknowns, of sums, products, differences and whole
powers:

* **Several loops can be read at once** (`loops_read`), and what is read is all there is to know (`determined`).
* **They can all be kept exactly when the missing parts do not make `1`** (`kept_iff`), over the fractions or any field that has them. `1` is made if it
  is a sum of the missing parts, each times some polynomial.
  * If `1` is made, nothing fits, in any numbers that count without end (`clash`).
  * If not, all of them are kept together. The book fits, lines outside the loops keep their values, and the old numbers stay apart (`mutual_kept`).
* **Kept, they say no more than the loops** (`mutual_least`).
* **Over the complex numbers keeping is the same as having values** (`values_iff`). That is Hilbert's Nullstellensatz, which is known. So
  keeping is never safer, or less safe, than the complex numbers.
* `x = y + 1` with `y = x + 1` makes `2`, so nothing fits wherever `2` can be undone (`twoWay_clash`). Where `2` is `0` it fits (`twoWay_mod_two`).

Not covered: division or opened pairs among the definitions, and a way to find whether `1` is made. A Gröbner basis decides it, but that is not proved
here.

### Slopes (`Slopes.lean`, `SlopesReal.lean`)

Put `x + s` for a line `x`, and every line that rests on it becomes a series in `s`. What stands before `s` is its slope. `Slopes` in `cott-ledger` works
this out with no limits. Proved, over any numbers that hold the whole numbers apart, unless it says otherwise:

* **What moves simply moves in exactly one way** (`moves`): one series for each line, starting where the line was, with everything still fitting. The lines
  that do not rest on `x` are held still. A line moves simply (`Simple`) if it is one of these:
  * a sum, product, difference, whole power, or a division by something that can be undone;
  * a side of a pair whose two sides differ by something that can be undone;
  * on a loop that does not follow itself step for step: `1`, less how much its definition follows it, can be undone.
* **The method in the Java finds it**, one part at a time, for a division (`over_next`), a pair (`side_next`) and a loop (`loop_next`). For a loop, leave
  the next part out and see by how much the definition misses.
* **Over the real numbers they are the ordinary derivatives**, of every order (`real_slopes`), for any smooth functions that fit. There are such functions
  wherever things move simply (`fitting_exists`), by the implicit function theorem, which is known.
* **Where two sides meet, "not settled" is the right answer.** Nothing fits `y * y = x` moved from `0` (`meet_none`), and two series fit
  `y * y = x * x` (`meet_two`).
* Worked through: `y * y = x` at `1` has slope `1/2` on the side `y = 1` (`root_slope`), and `y = x + y * y` from `0` begins `x + x² + 2x³` (`tree_slopes`).

Not covered: a pair or another loop inside a loop, if it rests on the loop's own unknown; unknowns defined through each other; a power whose number moves;
and whether the Java's code does what these rules say.

### Measuring (`Measured.lean`)

A measurement says how one line stands to another, less, the same or greater, and is recorded beside the book. No line changes. An answer then
has to agree with all that was measured (`Measured`). The measurements are a set, so their order carries nothing. Proved, over any ordered
commutative ring unless it says otherwise:

* **What was still possible can be measured, and then it is so** (`measured_so`), and what has been measured can still all be met at once
  (`measured_fits`). What was ruled out cannot be measured, since nothing would fit any more (`ruled_out`).
* A measurement keeps exactly the possibilities that agree with it (`measured_exact`) and never makes any (`measured_narrows`).
* **What rests on the same pair then agrees.** Once one side is known to be the greater, both have one value (`pair_told`).
  Measure that `√2 * √3` is the same as a separate `√6`, and either sign is still possible. Measure the sign of the product, and `√6` has that
  sign too, and the other can no longer be measured (`six_told`, `six_refuses`, in the reals).
* **What shares no choice with it is not touched** (`measured_apart`), though the two may share lines that have one value whatever is chosen,
  such as whole numbers (`measured_apart_whole`). So the ledger may leave such measurements out of a question.
* **Measuring is what tells two sides apart.** Before, the two roots of `2` have the same answer. After one is measured against `0`, one is
  `√2` and the other `-√2` (`root_told`). The names of lines still carry nothing, if what was measured is renamed too (`measured_rename`).

### What is above what (`Compared.lean`)

`x < 1` and `0 <= x` say what is above what. `Above` in `cott-ledger` answers `x <? 1` by adding up what was said until the opposite cannot be so. Proved, over any
ordered numbers, fractions included, unless it says otherwise:

* **If a sum of facts cancels, nothing fits** (`cancels`): facts that are each taken some number of times, never below zero, come to zero, and one that is above zero is among
  them. This holds in any algebra, also where order matters, if what is compared is a number in it. So `u J r v` can be compared though none of its letters can.
* **The answers are right** (`below_right`, `same_right`). Two things are the same if each is *certainly* at most the other.
* **Possible is not certain.** After `x >= 0`, no answer to `x =? 0` but "not settled" is right (`one_side_open`). `cott-ledger` said `same` until 2026-12-26, since it took
  "not settled" for a yes (`rushed_wrong`).
* **Without products nothing is missed** (`numbers_fit`). Either some sum cancels, or there are numbers that fit all the facts. So "not settled" then means that it can be
  either (`truly_open`). This is Farkas' lemma with facts above zero, which is known.
* What is never there with both signs cannot cancel, so those facts can be left out (`one_sign`).

Not covered: which products are enough where they are needed, that the Java's search finds the sum if there is one, and whether its code does what these rules say.

### Comparing exactly (`Tables.lean`, `Exact.lean`)

`Reals` in `cott-ledger` compares two values by the sign of their difference. It narrows bounds until they leave `0` out, or fall inside the smallest gap the
value allows, and then says `0`. If that gap were wrong, two different values could be called the same. Proved:

* **The gap is right** (`gap`). A value that is a zero of a polynomial with fractions, and is not `0`, is no nearer to `0` than the first part of it that is not
  `0`, over itself and the largest part after it.
* **The polynomial is right.** A value is a zero of the polynomial of its table, under every choice of sides (`table_zero`), and the rounds in the Java
  work that polynomial out (`rounds_right`). The method is known, from Faddeev and LeVerrier.
* **The bounds are right.** Each step rounds outwards, so bounds always hold the value, and with more bits they close in on it, for fractions, sums,
  products, halves, roots and the sides of a pair (`closes_of` to `Closes.side`).
* **So the comparison always ends, and what it tells is the sign** (`compare_exact`), `0` included. `√2` against any fraction is worked through
  (`root_two_told`).

For an entry that mentions itself, that the bounds close in is the next section. Not covered: whether the Java builds the right table, or its code does what
these rules say.

### Finding the real zeros (`Sturm.lean`, `RealRoots.lean`)

An entry that mentions itself is a zero of a polynomial, and `RealRoots` in `cott-ledger` finds the real ones by signs alone. It lists the polynomial, its slope and
then remainders with their signs turned, and counts how often the sign changes along the list. Proved, for any polynomial with real parts:

* **Between two places the changes drop by the number of zeros there** (`sturm`), a repeated zero counted once. That is Sturm's theorem, which is known.
  Sizes above `0` do not matter (`rest_step`), and there always is such a list (`chain_exists`).
* **Going out ends with all the zeros inside** (`far_ends`, `far_all`).
* **Cutting always ends**, with each zero alone between two places, in order and none missing (`found_ends`, `found_right`). So a zero can be known by its place
  in the order.
* **Narrowing keeps the zero** (`round_right`), also where it is repeated and the sign does not change, and the bounds close in on it (`narrowed_closes`).
* **Together** (`real_roots`): every real zero is found once, with bounds of the kind `compare_exact` needs. So comparing is exact for these entries as well.

Not covered: whether the Java's code does what these rules say.

### Counting bases (`Counts.lean`)

How `Counts` in `cott-ledger` compares values it cannot work out: ask how many of each base they are. Proved:

* **One method for `+` and for `*`** (`counted_total`), for any related pair (`OpPair` in `Powers.lean`) whose numbers can be subtracted. Joining values adds
  their numbers, completing takes away, and acting multiplies. So `3 * x + 4 * x` is `7 * x` and `2^3 * 2^4` is `2^7` for one reason,
  that `3 + 4` is `7` (`same_counts`). The numbers can be any reals.
* **Nothing has to be factored.** `apart` takes out common divisors until there are none. It always ends, its bases share no factor
  (`apart_coprime`), and every number there was is made of them (`apart_makes`). `8`, `9` and `648` end as `8` and `9`, not as primes.
  How often a base divides says how many of it there are (`counted_by_dividing`).
* **Products of fractional powers of such bases are the same exactly when the numbers are** (`same_iff`), since none but the empty one is `1`
  (`none_of_each`). `method` puts the steps together, for any positive whole numbers to any fractional powers, so roots and quotients too.
* **The order.** If all the numbers lean one way so do the values, also for reals and bases below `1` (`leans`). Otherwise it is the side of `0`
  a sum of logarithms is on (`order_by_logs`). For fractions that differ that sum is not `0` (`logs_ne_zero`), so close enough bounds always tell
  (`bound_tells`, `bound_enough`).

Not covered: the error the Java allows in its logarithms, sums of bases by `+` that turn out to be related, and questions that need both
levels at once.

### Powers of negative and imaginary numbers (`HalfTurns.lean`)

`((-1)^2)^(1/2)` is `1`, and `(-1)^1` is `-1`. What goes wrong is that `1` does not say it came by going half way round twice. Proved:

* **As values, the laws clash.** Wherever `1` is not `-1`, a power of a power cannot always be the power by the product (`powers_clash`), and powers
  cannot always go through products (`products_clash`).
* **Let a number keep its count of half turns, and every law holds** (`pow_pow`, `mul_pow`, `pow_add`). It is then a size and a count, and a power takes
  that share of the count. `-2` is size `2` with count `1`, and `i` is size `1` with count `1/2`. Each root is then one number (`root_iff`).
* **What a value forgets is full turns** (`same_value`), and what then goes wrong is exactly those turns, taken to the power (`off_by_turns`).
  Two negative numbers are off by one (`product_off`), and with only one of them nothing is off (`product_fine`).
* **`i^4` has the value `1`, and its fourth root is still `i`** (`quarter_four`). Counted one turn further, `i` has the other square root (`quarter_other`).
* **A root of anything that can be undone can be kept** (`root_kept`): one new value and a loop `x^n = b`, over any numbers. `b` may be negative, or `i`, or
  `3 + 4i`, which is no fraction of a turn.
* **Imaginary exponents** keep the laws as well, if a number is kept as its logarithm (`kept_laws`). They turn turning into size. So `i^i` is a real number, `exp(-π/2)`
  with no full turns (`i_to_i`), and every other count gives a different one (`i_to_i_apart`).

`π` and `exp` appear only for imaginary exponents, and to show that the complex numbers have room for every fraction of a turn at once
(`half_turns_exist`).

Not covered: a size and a count for numbers such as `3 + 4i`, whose count is no fraction, and roots of `0`.

### Links (`Links.lean`, `Turns.lean`)

A link says how the place of one node is turned into the place of the next, and never what a node comes to. `cott-ledger` reads links in three
ways, by one pair, by two coupled pairs, and for values. Proved:

* **Every link can be met exactly when each node has a place that all loops through it bring back** (`labels_iff`), whatever a place is
  and however large the graph. Which path was found first does not matter (`first_path`).
* **Where a place is a step, up to some that are not told apart, every loop has to be one of those** (`labels_mod`). A twist is a loop that is
  one of them for a coarse reading and not for a finer one. This covers coupled pairs, where order matters.
* **Signs count full turns, for any steps** (`count_swing`; `Spiral.lean` has it for eighths). The count of a loop is the same from every
  start (`turns_anywhere`) and in every order (`turns_perm`), and going back undoes it (`count_back`). Half a turn goes the way it is told.
* **Every node can have a direction and a count exactly when every loop comes back with no turns** (`sheets_iff`), or with a multiple of `k` if the
  count is kept up to `k`. `k = 2` is a choice of square root and `0` keeps the count in full, as a logarithm does.
* **Values for steps clash for one reason only** (`together_iff`): some of the loops use every step an even number of times, and an odd
  number of them get the wrong sign. If no part of such a set clashes, leaving any one loop out makes the rest fit (`clash_least`). The magic
  square is one such set.

The definitions of the count use signs only. Angles appear in `count_swing` and `turns_swing`, which check it, and in the proofs that rest on them.

Not covered: pairs that never come round, that the search in `Together` finds a smallest set, and that its loops always ask for a product of the right
size.

### Zeros inside a loop (`Around.lean`)

As `x` goes once round a loop, a polynomial in `x` turns, and how often it turns says how many zeros are inside. `Around` in `cott-ledger` counts
that without working out any zero. Each straight side of the loop is held by a few points. If they all lie to one side of zero only the ends
matter, and if not, the side is cut in half. Proved, for any polynomial over the complex numbers:

* **The points hold the curve** (`held_curve`), and going halfway between neighbours gives the points of each half exactly (`net_first`,
  `net_second`).
* **Cutting ends exactly when no zero is on the side** (`counted_iff`). So a count that was reached needs no other check.
* **The count is right** (`turns_eq`). It is how often the loop goes round each zero, added up, each zero as often as it is repeated. The loop
  may cross itself and go round either way.
* **In a box it is the number of zeros inside** (`box_count`). Cut the box where no zero is, and the two parts add up (`inside_cut`), so only one of
  them has to be counted and none is lost. That is how `zeros` finds them all.

That turning counts zeros is known (the argument principle). For a polynomial it needs no integrals: turning adds up over the factors `x - r`.

Not covered: the exact test for a zero on the loop, and dividing out what the top and bottom of a fraction share.

### Finding every zero (`Finding.lean`)

`zeros` divides out repeats, doubles a box until every zero is inside, and then cuts boxes in two until each holds one zero and is small enough.
Proved, for any polynomial but `0` (`zeros_end`):

* **It always ends.** Doubling does (`doubling_ends`). A cut can always be made, since each zero blocks only one place and the code has endless
  places to try (`shares_end`). And no run of cuts goes on for ever (`search_ends`): each cut makes a box smaller by a fixed share, and zeros that
  differ are some way apart.
* **What it ends with is right** (`search_finds`). Every box is small enough and holds one zero, and every zero is in exactly one box.
* **Where the cuts are made does not matter**, as long as each is between `7/16` and `9/16` of the way and no zero is on it.
* **Dividing out what a polynomial shares with its slope** leaves the same zeros, each once (`once_roots`).

Not covered: how long it takes, and how often each zero was repeated, which the code counts again at the end.

### Debts that move (`Debts.lean`, `DebtsNear.lean`, `DebtGraph.lean`)

What nodes have to spare, or are owed, moves along links, and a link delivers what was sent times a rate that can be undone. These are
the claims `Debts` and `DebtGraph` in `cott-ledger` were tested on. All are for a finite graph, and the first three for one whose nodes
are all joined. Proved:

* **The loops alone decide what can settle** (`settles_iff`). Bring every debt to one node, each times what the way there does to
  it. It all settles exactly when that total is made of what loops change: multiples of `g - 1`, where a loop multiplies by `g`. This holds in
  any commutative ring, so the next two are one theorem.
  * *In fractions* it is all or nothing. Everything settles exactly when some loop comes home changed (`settles_all_iff`). If none does, one number
    is stuck, the total (`settles_iff_total`).
  * *In whole amounts*, with a loop that flips, it settles exactly when the total is even (`settles_int_iff`).
* **One loop with a lone `1`** is settled by the value of `x = 1 + g * x` (`loop_value`), which is `1/(1 - g)` (`loop_value_eq`), and at
  `g = 1` by nothing (`drift_no_value`). After `n` rounds of chasing, what was sent misses that by `g ^ n` times it (`chase`).
* **Every flow is a part that runs downhill and a part that circles, in one way** (`split`), also where links flip or multiply. The parts
  are perpendicular, so the sizes add as squares (`split_size`), and running downhill is the smallest way to settle
  (`downhill_least`). For plain links this is the discrete Hodge decomposition, which is known.
* What is left when all has settled is fixed by what there was (`settled`).
* **Neighbours are enough** (`neighbours_settle`, `neighbours_share`). If every link carries the ledger's share of how far downhill it
  runs, over and over, the debts close in on that state. The limit is in the reals.
* **What lands at a closing** is what comes along the links and, at `*`, a corner of one change times the other (`lands`). A round that
  clears the links leaves only the corner (`leaves_corner`).
* **A root is a debt that shrinks and never clears.** At `x * x = a` each round's debt is its own corner (`round_debt`). Once
  there is some to spare, each round leaves less than a quarter of it (`round_shrinks`), and for `2` no fraction clears it (`never_clears`).

### Graphs with a branch node (`Wires.lean`)

A line joins exactly two places. To use a value twice the graph has a **branch**, a node whose three legs carry the
same value. So nothing is copied, and sharing is visible. A graph is a constraint on the values at its ends, and any
graph can be read from the other end. What the `*` node does is left open (`m`), to see what forces it. The setting is
close to graphical linear algebra. Values are in a commutative ring. Proved:

* **Numbers are graphs of `+` and branch** (`count`), and multiplying them is joining end to end (`count_seq`).
* **Fractions are `p` forward and `q` backward** (`ratio_eq`). `1/0` and `0/0` are good graphs too: the first holds one
  end at void, the second says nothing (`one_over_zero`, `zero_over_zero`).
* **Adding then branching is branching then adding** (`plus_branch`).
* **`+` and branch cannot multiply two values.** Such graphs keep proportion (`plain_scale`), so none gives `x * x`
  (`no_plain_square`). One branch and a `*` node do (`square`).
* **The two kinds of multiplication are one, by the linking rule.** `Linked` says it does not matter whether one closes
  by `+` or by `*` first. As a graph it needs a branch, and it is distributivity (`linked_iff`). With it, and unit
  changing nothing, a number fed into the `*` node acts as its graph of `+` and branch (`fed_eq_count`). Without it that
  fails, even for a commutative and associative `*` with the same unit (`unlinked`).
* **`i` and a square root of `2` are graphs on two lines, with no `*` node** (`turn_turn`, `halfDouble_twice`,
  `turns_plain`).

### One graph run both ways, and the logarithm (`Logs.lean`)

A number graph has one kind of joining node besides branch. Here that node is a parameter: `split` puts in `+` and
`polarize` puts in `*`. Run with `+`, `n` rounds give `n * x` (`rounds_plus`). Run with `*`, they give `x ^ n`
(`rounds_times`). A `LogRow g x l` is one graph of a fraction run both ways, giving `x` by `*` from the base `g` and
`l` by `+` from `1`, with `x` positive. Values are real numbers. Proved:

* **A number graph is its own mirror image**, for either operation: exchanging branch with the joining node is reading
  it from the other end (`mirror_rounds`). This stops at fractions (`mirror_not_fraction`).
* **Both sides held equal by a branch**, closing to void by `+` leaves only `0` (`equal_sides_plus`), and closing to
  unit by `*` leaves `1` and `-1` (`equal_sides_times`).
* **The rows are the logarithm, exactly where it is a fraction** (`logRow_iff_logb`). Every fraction has exactly one row
  (`logRow_complete`), no value has two logarithms (`logRow_unique`), and multiplying on one side is adding on the
  other (`logRow_mul`). Which graph is used for a fraction makes no difference (`run_times`).
* **"Positive" is a choice the graph does not make.** A half allows both square roots (`half_both_signs`).
* **There are gaps.** In base two the only fractions with a row are the whole powers of two (`two_row_iff`), so `3` has
  none (`three_no_row`), and the values with rows are not closed under adding (`rows_not_add`). Rows still come as
  close as one likes to any positive value (`logRow_dense`).

### Logarithms that branch off the counting numbers (`Trunk.lean`)

`Logs.lean` is given its base. Here the base is a count of `+` from unit, so the counting numbers are a trunk and each
starts a branch on which rounds are run by `*`. Proved:

* **Every logarithm to a counting base grows from one unit line**, which gives both the value and its logarithm
  (`grown_iff_logRow`). On the branch of `1` nothing grows (`unit_branch`).
* **Changing the base multiplies the logarithm** by one fixed amount (`logRow_change`).
* **Two bases share a branch exactly when both are whole powers of one number** (`same_branch_iff`).
* **Every number from two on is a power of exactly one first base** (`first_unique`), and different first bases never
  meet (`first_apart`). So the branches sort the trunk, with none left out and none counted twice.
* **The first bases are more than the primes.** Every prime is one (`prime_first`), and so is `6` (`six_first`).

### Three small results (`NullPair.lean`, `Order.lean`, `Steps.lean`)

From the [hypotheses](docs/hypotheses.md), where they are H3, H9 and H10. Proved:

* **One null pair opens every whole sum and product** (`NullPair.opens`), in any ring, and nothing collapses if the
  ring is not trivial and has no torsion (`NullPair.independent`). A quarter turn, a second root of one, an idempotent
  and the golden ratio are examples (`quarter`, `root_of_one`, `idempotent`, `golden`). This is expected, since such a
  pair makes the two by two matrices.
* **Powers of counting numbers are ordered by counting** (`lt_iff_count`): `√5` comes before `2 ^ (7/6)` because `125`
  comes before `128` (`sqrt_five_lt`).
* **Among the real numbers, order is whether `x + z * z = y` can be completed** (`atMost_real`). Among the complex
  numbers it always can (`atMost_complex`).
* **Induction can start at any node**, if the moves can be undone (`induction_from`, `int_induction_from`).
* **The linking rule is needed only for single steps**, on any carrier that the steps reach (`linked_of_steps`). On the
  integers one step is enough, and gives ordinary multiplication (`int_linked_of_step`). For fractions a step of `1` is
  not enough: rounding down passes it (`rat_step_not_enough`).

### One graph, other operation pairs (`Pairs.lean`, `Mirror.lean`, `Powers.lean`)

From [H12](docs/hypotheses.md). Both operations are left open, with void and unit. Proved:

* **Every graph is carried with its nodes** (`runs_carry`). If a one-to-one map carries one pair of operations to another,
  no graph can tell them apart. Power sums are ordinary `+` in this sense (`power_carries`), the parallel sum among them.
  The count `n` then reads as `n^(1/k)` (`power_count`).
* **The base of a logarithm is a unit** (`logRow_iff_units`): the rows are one graph run in two pairs, each from its own
  unit. That base is never the present pair's void or unit (`base_new`).
* **The power chooses the foundation's root.** The sides of a pair satisfy `aᵏ = i` or `-i` (`power_sides`).
* **`max` and the geometric mean are different**, though `*` distributes over both (`greater_linked`, `geometric_linked`):
  `x + x = x` holds in no ring but the trivial one (`idempotent_not_ring`), and by `max` all counts from one up are the same
  (`greater_count`).
* **`+`, the parallel sum and unit build multiplication**, with no `*` node: on positive values (`mirrored_product`), and
  with void and negatives in every commutative ring where doubling loses nothing (`mirroredAll_product`). The second graph
  meets the parallel sum only where the sum is unit, so no division by zero arises (`product_of_unit_sums`).
* **It needs unit, and the right mirror.** Without unit no graph multiplies (`unitless_no_product`,
  `unitlessAll_no_product`), and `+` with unit alone never squares (`sumOnly_no_square`). With the mirror taken through `-x`,
  the same graph gives one half whatever goes in (`negMirrored_product`).
* **Two related operations are one structure** (`OpPair`): values that join, and numbers that act on them. `+` with `*` and
  `*` with `^` are both cases, and choosing a base turns either into ordinary arithmetic (`OpPair.base_carries`).
* **With `*` and `^` in the graph, order appears.** Linking holds with the exponent on one side only (`powers_linked`,
  `powersBack_not_linked`), rounds are towers and no longer read as fractions (`powers_tower`, `tower_not_seq`), and a
  foundation of two different sides exists on the complex numbers but its sides cannot change places (`powers_sides`,
  `powers_sides_ordered`).
* **`1` goes from unit to void** when `*` takes the place of `+` (`one_changes_role`). Exchanging the two keeps them apart
  and starts the towers one step earlier (`exchanged_tower`), but leaves no two values as sides (`exchanged_no_sides`).

### Directions and full turns (`Spiral.lean`)

From [H7](docs/hypotheses.md). A direction is a pair that is not reduced, and nothing in the file uses `π`, an angle or a
transcendental function. Proved:

* **The powers of `1/1` lie on a spiral that never repeats** (`spiral_injective`), while their directions repeat every
  eight (`spiral_sameWay`). Reducing the pair throws away one `16` for each full turn (`spiral_eq`).
* **Two separate counts agree** (`walk_agrees`): the `16`s left in the pair, and how often a walk by eighth turns passes the
  starting direction, found by signs alone. A walk that comes back is the number `16 ^ turns` (`walk_closes`).
* **Full turns belong to the loop.** No labels on its nodes count them (`ring_no_count`), though they do with any one link
  left out (`ring_but_one`). So a node needs two numbers and not three.
* **The square root twists** (`roots_twist`). Four plain values round zero have two roots each, and no choice keeps every
  neighbour near. With one link left out a choice exists (`roots_but_one`), as it does on a loop that misses zero
  (`roots_settle`).
* **The spiral is not a general notation.** `3/4` is nowhere on it (`three_four_off`) and is no fraction of a turn
  (`three_four_never_back`). Turning back must be done by the inverse, since `1/1` and its mirror image both reach `16`
  (`mirrored_eight`).

### A twist that one pair cannot have (`Squares.lean`)

An orientation is a step up to any multiple but `0`. Proved:

* **When steps commute, a square cancels** (`square_cancels`): `x`, `y`, back by `x`, back by `y`.
* **Two half turns from coupled pairs make a square that twists** (`Coupled.square_twists`), whichever way each half turn
  is taken. So the twist is settled where neither half turn is.
* **Once round is a twist, and twice round is not** (`once_round`, `twice_round`). The second time round can be tilted until
  it runs backwards, and every loop on the way closes (`Coupled.tilt`, `tilted`). With one pair a half turn is `a` or `-a`,
  with nothing between (`no_tilt`).

### Nine steps that cannot all have values (`MagicSquare.lean`)

Two coupled systems side by side, and nine steps made from them in a square. Proved:

* **In every row and column the steps commute** (`MagicSquare.commute`), so order plays no part within a line.
* **Every line multiplies to `1` but the last column, which gives `-1`** (`MagicSquare.lines`). Such systems exist
  (`MagicSquare.exists_beside`).
* **No nine values multiply the same way** (`MagicSquare.no_values`), whatever numbers they are, if they commute and `1` is
  not `-1`.

### A paradox is an undrawn distinction (`Undrawn.lean`)

A graph is a family of closings, and every place is given a value, any at all. Where a closing does not hold, two values meet
at one place. Drawing it takes them for two: what the sides do close to is a side of a new distinction that closes to the
old place, and its other side is what was missing. `2 + 2 = 5` is `{4, 1}` closing to `5`. Proved:

* **Draw the closings that do not hold, and all of them hold, with no value changed** (`undrawn`). A set of closings is
  enough to draw exactly when it has every one that does not hold (`drawn_iff`).
* **It asks for no law, and for one thing: that a pair can always be completed the way the new distinction closes**
  (`undrawn_iff_completes`). Addition can. Multiplication cannot, since nothing takes `0` to `1`
  (`not_completes_polarize`). The operations are any two functions.
* If completing has one answer, what is missing is settled (`drawn_unique`), and it is nothing exactly where nothing was
  wrong (`missing_iff`).
* **`x + c = x` is missing `-c`, whatever `x` is** (`drift`), and once that is drawn `x` can be anything.
* **`2 + 2 = 5 = 3 + 3` is a dipole**: it is missing `1` and `-1` (`twosAndThrees_missing`), and the gap between what two
  closings at one door are missing does not depend on the door (`dipole`).

The values are given here. Which values leave fewest closings to draw is not addressed, and neither is the program that
searches for them.

### A law that fails is an undrawn distinction (`Laws.lean`)

Nothing in a graph is simplified, so nothing needs a law. Here the two operations are any two functions, and every
expression is a place of its own. Proved:

* **The grid can always be followed**: from any values at the start, there is exactly one way to give every place a value
  so that every closing holds (`Route.follow_iff`).
* **A law says that two routes arrive at one place**, which is one more closing, and the only one that can fail
  (`Route.only_the_meeting`).
* **Where it fails, drawing the one missing distinction makes the whole grid hold** (`Route.law_drawn`), and a law is true
  exactly when nothing is ever missing (`Route.law_iff`). This asks only that the new distinction can be completed.
* Subtraction has neither law. Grouping it the other way is missing `2c` (`Route.sub_grouping`), and turning it round
  `2(b - a)` (`Route.sub_order`).

A law is therefore what a shortcut needs, and following the graph needs none. The loop codes below are such a shortcut, and
assume a field.

### What a loop says (`Loops.lean`)

Follow a loop once round from `x`. Each step is a distinction with one place known, so it adds, multiplies, takes from or
divides into something. Values are in a field. Proved:

* **The whole trip is `x ↦ (a·x + b)/(c·x + d)`** (`goes_trip`). Its code is `[c, d - a, -b]`.
* **A place comes home exactly when the loop can be followed from it and `c·x² + (d - a)·x - b = 0`** (`home_iff`). Both
  are needed. The code of `1/(1/x + 1) = x` is answered by `0`, but the way from `0` divides by `0`, and nothing comes home
  (`blocked`).
* **A loop is a pair nobody drew**: two different places that come home close to `-(d - a)/c` and `-b/c` (`two_homes`).
* As the numbers go to `0` there is one answer at most (`one_home`), then a drift, where every trip is off by the same amount
  and nothing comes home (`drift_off`, `drift_none`), then every place that can be followed (`still_home`).
* **Where the loop is started does not matter.** The places that come home match one to one (`home_around`), and the code
  is the same one seen from elsewhere (`form_around`). Backwards, every sign turns, up to scale (`form_back`).
* **A drift does have a home among unreduced pairs, and it is `1/0`** (`drift_home`, `add_one_home`). That is a pair and
  not a number.

Loops that use `x` twice, as `x * x = x` does, are not covered, and neither is the program that follows loops.

### The foundation (`Foundation.lean`, `Sides.lean`)

`a` and `b` are the two **sides** of a distinction, and their labels may depend on the reading. `Foundation A l`
says the labels cancel under each operation. Until 2026-12-22 it asked for the same two values in both readings.
That is now the special case `ValuePair` (`valuePair_iff`). Rechecked for sides:

| result | for sides |
|---|---|
| independent of the operations' names and of the side one stands on | holds (`Foundation.swap`, `Foundation.across`) |
| the four opening rules | hold, each pair in its own reading (`Foundation.four_rules`) |
| the sides are neither void nor unit | in any reading that sees the distinction (`Foundation.ne_neutral`) |
| numbers count rounds of `split` | holds if `split` sees the distinction (`rounds_count`) |
| the shape forces the foundation | holds if operations can be undone and the shared pair is read oppositely (`foundation_of_shape`) |
| `a * a = -1` from distributivity | **fails**: every trade is a counterexample (`trade_not_square`) |
| the integers have none | **changes**: they have foundations, but `polarize` never sees the two sides apart (`int_foundation`, `int_polarize_blind`) |

### Proved for value pairs and in general

* **The names are relative.** Exchanging `split` and `polarize` everywhere keeps the graph, every value and
  consistency (`forget_swap`, `value_swap`, `consistent_swap`). The foundation is unchanged by it too
  (`Foundation.swap`).
* **Pairs are unordered.** Mirroring every partition keeps consistency (`consistent_mirror`).
* **The four opening rules**: `split(void) = polarize(unit) = {a, b}` and
  `split(unit) = polarize(void) = {void, unit}`. The second pair needs only the neutral values.
* **The values are neither void nor unit** (`ValuePair.ne_neutral`). So in `polarize(1) = {-1, 1}` the `1` on
  the right cannot be the unit on the left.
* **The first distinction that can be seen.** Any `x` opens into itself and a neutral. That shows two different
  values unless `x` is that neutral (`neutralOpening_visible_iff`), and there the foundation supplies `{a, b}`.
* **Numbers count rounds.** Recursing `split` from void for `n` rounds leaves `n` copies of `a` and `n` of `b`,
  and the whole is still void (`rounds_consistent`, `rounds_count`).
* **`a * a = -1` does not follow.** On a four-value clock there is a value pair, both operations are associative,
  and `a * a` is void (`clock_valuePair`, `clock_assoc`, `clock_not_square`, `clock_cross`).
* **What makes it follow.** Distributivity and an absorbing void are enough (`squareIsMinusUnit_of_distrib`), so
  it holds in every commutative ring (`ring_square`). In the Gaussian integers the pair is `{i, -i}`
  (`gaussian_valuePair`): sum zero, product one.
* **The integers have no value pair** (`int_no_valuePair`). `-1 + 1 = 0` is only its additive half there.
* **`~>` and `=>`.** For two different integers, the value of their node determines the operation
  (`int_op_determined`). `{-1, 1} & {0, 1} = 0` has exactly one consistent reading (`int_link`).

### Shared nodes (`Shared.lean`)

`Graph` is a tree: every node has one parent. `Net` lets two nodes open into the same pair, and lets a node lie
inside its own opening. A `Perspective` on it gives every node a value and every opening an operation, with
two openings of one node opposite. The foundation is then a graph, `foundationNet`: two nodes that share both
of their openings, `{a, b}` and `{void, unit}`. Proved:

* **Sharing a pair links two nodes.** If a perspective tells them apart, it reads their openings of that pair
  opposite ways (`Perspective.way_of_shared`).
* **Of three nodes sharing a pair, each perspective collapses two** (`Perspective.collapse_of_three`). This limits
  a perspective, not the graph: which two can differ from one perspective to the next.
* **The shape does not say which node is void**, nor which side is `a` (`foundationNet_symm`).
* **The shape forces a value pair**, if either operation can be undone (`valuePair_of_shape`). A perspective
  that tells the two sharing nodes apart, and `a` from `b`, reads the two nodes as the two neutral values and
  `{a, b}` as a value pair. Conversely every value pair is such a perspective
  (`ValuePair.perspective`).
* **In ordinary arithmetic the shape is looser**, because `0 * u = 0` for every `u`. Any `a` gives a perspective:
  void is `0`, the pair is `{a, -a}`, and unit is read as `-(a * a)` (`ringPerspective`). For `{2, -2}` all four
  values differ (`int_two_injective`). For `{-1, 1}`, unit collapses with `-1` (`int_one_collapses`).

### Judged by all perspectives together (`Meaningful.lean`)

A collapse is relative to the perspective that makes it. So a graph is `Meaningful` in a reading if every two of
its nodes are told apart by *some* perspective. Proved:

* **Any number of nodes can share one pair meaningfully**, given a value pair with void and unit different
  (`fan_meaningful`). For each node there is a perspective that singles it out.
* **With three or more, no single perspective shows the whole graph** (`fan_no_whole_view`). `three_share` has both
  at once on the clock.

### A perspective as a place to stand (`Standing.lean`)

The working definition since 2026-12-22. The files above give a node only the value its pair closes to, so nodes
collapse whenever there are too few values. Their theorems hold for such value-only perspectives. Here there
are no values: two nodes are `Alike` from `x` if a rearrangement of the graph that leaves `x` in place carries one
to the other. Proved:

* Where one stands is told apart from everything else (`alike_self`).
* From one of several nodes sharing a pair, all the others look alike (`fan_others_alike`, `fan_self_apart`). So
  what collapses changes with the standpoint.
* **The foundation's two distinctions are seen from different places.** From outside, neither is seen
  (`foundation_outside`). From void, void is told from unit but not `a` from `b` (`foundation_from_void`). From `a`
  it is the reverse (`foundation_from_a`).

### The bank (`Bank.lean`)

A classical model. A transaction's entries over all accounts add to zero, and an account sees only its own. An
account `Knows` a fact if any two transactions that look the same to it agree on that fact. Proved:

* What everyone else gains, together, is the negative of what lands here, and the account knows it
  (`rest_eq_neg`, `knows_rest`).
* With a third account, it does not know any one other account's entry (`not_knows_other`), and being paid looks
  the same whoever paid (`payer_hidden`).
* One transaction is `m` on one side and `-m` on the other, and paying `m` one way is paying `-m` the other way
  (`two_sides`, `transfer_reverse`).

This is ordinary missing information throughout: the whole ledger exists, and each account sees part of it.

### Currency exchange (`Exchange.lean`)

One trade of `d` dollars for `e` euros, with two sides. Read as movement (`split`), the dollars are `-d` and `d`.
Read as a rate (`polarize`), what each side gets for what it gives is `e/d` and `d/e`. Proved:

* **The same two sides cancel both ways**, to void as movement and to unit as rates (`Trade.foundation`). So the
  foundation is the pair of sides, and its numbers belong to the reading.
* Each side knows the other's label in either reading (`Trade.knows_other`).
* **The readings differ in what they ignore.** Movement grows with the size of the trade and the rate does not
  see it (`Trade.scale_split`, `Trade.scale_polarize`). Neither gives the other (`Trade.rate_hides_size`,
  `Trade.size_hides_rate`). Both together give the whole trade (`Trade.both_determine`).
* No trade has the same numbers in both readings (`Trade.labels_differ`), so no trade is a value
  pair.
* A trade is always seen as movement (`Trade.sees_split`). It is seen as a rate exactly when the two amounts
  differ (`Trade.sees_polarize_iff`): at an even rate `polarize` cannot tell the sides apart.

### Arithmetic from graphs (`Naturals.lean`, `TwoSided.lean`, `Rationals.lean`)

In the other files numbers are borrowed, because they are not what is being tested. Here they are, so the
definitions use only graphs. What is still borrowed is that a `Graph` is finitely built, which is where
induction comes from. Proved:

* **Natural numbers are graphs.** A `Count` is void, or one more round of `split`. Adding continues one number's
  rounds where the other's stop (`Graph.graft`). Multiplying puts a copy of one number in place of each round of
  the other (`Graph.copies`). The Peano axioms hold (`Count.succ_ne_zero`, `Count.succ_injective`, `Count.ind`),
  and so do the laws of arithmetic.
* **Distributivity is the same thing as copying.** It is a theorem for copying (`Count.add_mul'`), and any
  operation that distributes and leaves a number alone at one round is copying (`Count.eq_mul_of_distrib`).
* **Copying is a choice.** `Count.twisted` has the same numbers, adding, void and unit, and a `polarize` that does
  not distribute (`Count.twisted_not_distrib`). So the graph supplies counting and adding, and ordinary
  arithmetic adds one thing: that `polarize` closes counts by copying.
* **Integers and fractions are one construction.** Put a number on each side. Two pairs are the same if crossing
  them agrees (`SameClosing`). With `+` that gives the net and negatives (`Balance`), with `*` the rate and
  reciprocals (`Rate`). In each, the *other* operation has to be carried across, and that is where distributivity
  is used: the sign rule and the addition of fractions are the same step.
* **Pooling is not adding.** Throwing two trades together depends on their sizes, so it is not an operation on
  rates (`pool_sees_size`).
* **The result is the rationals.** Rates of counts, on two sides, are a field (`fraction_isField`), and `ℚ` maps
  onto it one to one, keeping both operations (`rat_bijective`). A trade between counts is a foundation there
  (`trade_foundation`).

### The same whole in both views (`Whole.lean`)

A pair `(p, q)` can also be seen as `(p + q, p - q)`, which swaps the ratios `0, 1/0` with `-1, 1`. Give each part a weight that depends on that part
only, and let the whole be the sum of the two.

* If the whole is the same in both views, up to one fixed factor, the weights are the same everywhere or are squares (`weight_square`). No power, angle
  or smoothness is assumed. A part's share is then `p² / (p² + q²)` (`share_square`).
* Among whole powers only `2` keeps the whole, and `0`, where every weight is `1` (`only_square`).

This is the parallelogram law, which is known to single out the `2`-norm among the `p`-norms. It is for fractions only. **Open:** why the whole should be
the same in both views. The other powers go through if it is measured anew in each.

### Loops and shared ports (`Ports.lean`)

Every `+` and every `×` is a node with three ports, and a port holds a pair. Passing a node is a step on the pair.

* Past a `+` with `c` in its big port and past a `×` with `d`: `a² = 1`, `b² = d`, `a b + b a = c` (`third_sum`). The third sum of `Coupled` is the
  number in the big port of the `+`. One of each obeys the rule of a pair with sum `c` and product `d` (`rule`).
* With `1` in each `×`, a walk past four nodes that restores every value has `0` in each `+` and turns the pair into minus itself (`four_forced`).
  Six close so with `1`, eight when `c² = 2` (`six`, `eight`).
* No two such steps over an ordered field have `A² = B² = (A B)² = −1` (`no_three`).
* **The two ends of a shared port are an entangled pair**: steps at the two ends commute (`ends_commute`), and every distinction but `±1`
  disagrees with itself at the two ends (`shared_distinction`). A port that holds a number is a certain relation on one side (`holds`).

That `+` and `×` are the W and GHZ states is known (Coecke, Kissinger, Merry and Roy; Hadzihasanovic). **Open:** which ports hold numbers, and
why a chance is read from a relation as it is.

### A joint question from + and × (`Joint.lean`)

The first question of the three-outcome measurement (`CliffordMachine/ThreeOutcomes.lean`) is about two ports at once. Its outcomes are built here.

* Two of them are relations between the ports, each made by a chain of `×`, `+`, `×`, `+` with `k`, `1`, `2`, `1` at the free ports (`chain`).
  The third is a plain value at each port, and a fourth never occurs while the second port holds `k` (`read_never`).
* Two relations exclude each other when the loop through both returns after two rounds (`returns_iff`, `exclude`). No tables are added.
* That there are no other outcomes does add tables (`complete`). **Open:** a reason for that, or for why exactly one outcome occurs.

### Why three directions (`Directions.lean`)

A direction is a distinction on a port whose values come from `K`, and two are perpendicular when swapping them flips the sign.

* **Never four, if the order of `×` does not matter** (`no_fourth`): over any field with `2 ≠ 0`. What is perpendicular to `a` and `b` is a value times `a b` (`only_the_turn`).
* **A third exactly when some value squares to `−1`** (`third_iff`).
* With values whose order matters, as in the quaternions, there are five (`five_with_quaternions`).
* Two ports of whole numbers have three, whose product is the quarter turn of the second port (`two_ports`).

This is standard algebra. **Open:** why a value squares to `−1`, that is, why the graph has a loop or a second port that supplies it.

### What a sign says (`Reading.lean`)

A table gives a number to a value at each of two ends. Assume that where it is `0`, the two never occur together. Then, for a distinction made at both ends:

* the table turns into minus itself exactly when the same answer never occurs at both (`disagree_iff`), and stays as it is exactly when different answers never do (`agree_iff`);
* only one table, up to size, is certain for every distinction: that of a shared port, which is `0` exactly when the two values are the same (`only_one`, `same_iff`).

So two ends can disagree about everything and cannot agree about everything. **Open:** why a reading of `0` never occurs.

### The squared rule, with everything it assumes (`SquaredRule.lean`)

`F u v` is how often the two ends of a shared port give the values `u = (p, q)` and `v = (r, s)`, pairs of fractions. Three things are assumed:

* `Odds`: a frequency belongs to the value and not to the size of the pair, is not negative, exactly one answer occurs at each end, and turning or
  mirroring both ends alike changes nothing;
* `ZeroNever`: where the port's table reads `0`, the two values never occur together;
* `Asks`: a question with three outcomes has some frequencies, which send no message to the other end, and an outcome that comes to "the near value is
  `u`", given the certain relation on the other ports, leaves the far end as `u` does.

Then `F u v = (p s − q r)² / (2 (p² + q²) (r² + s²))` (`squared_rule`), the square of the reading as a share of the four squares (`share_of_squares`).
The questions are not assumed: one is built for every fraction `c` from `0` up to `1`, with outcomes at `1/0`, `c` and `−c` (`question`). The squared rule
meets all three assumptions, so they do not contradict each other. `ZeroNever` and `Asks` cannot be left out (`zero_needed`, `asks_needed`).
**Open:** why each of the three holds (for `ZeroNever`, see the next section); whether `Odds` can be weakened.

### Why a reading of `0` never occurs (`Never.lean`)

`ZeroNever` follows from two plainer statements (`zero_never`), without any question of three outcomes:

* `Settled`: what never occurs is settled by the port. Walking both ends past the same `+` or `×` leaves the table as it is, up to size, so a pair of
  values that never occurs becomes one that never occurs;
* `Something`: the port rules something out.

Such steps bring any two different values to any other two (`moves`), so a port can only tell the same from different. Different values cannot all be ruled
out, since an answer must occur at each end. So the same value is.

Without the rule one number is left open, the strength `l` from `−1` to `1` (`strength`): `F u v = (1 − l · level u v)/4`. If anything is ruled out it is `1`
or `−1` (`all_or_nothing`). Both statements are needed (`something_needed`, `settled_needed`). **Open:** why a port rules anything out.

### The same relation has the same odds (`Same.lean`)

Two assumptions of `SquaredRule.lean` follow from one: that turning both ends alike changes nothing, and that an outcome which says `u` leaves the far end as `u` does.
A relation to the far end is a table `T`, which reads `T v` at the far value `v`. The assumption is that if two tables read alike up to a renaming, `T' (S v) = W (T v)`,
their odds are the same (`Relational.same`). A renaming keeps perpendicular things perpendicular and sizes in proportion, so it may also add something
that the far end is not related to.

A port that has given `u` at the near end leaves one row, `row u`. An outcome that says `u` leaves the same row and an unrelated factor (`left_factor`). So the
squared rule follows (`squared_rule_of_same`, and `squared_rule_of_same_port` with the reason for `ZeroNever`), and the squared rule for any table meets the assumptions (`born_relational`,
`born_tells`). **Assumed here, and hidden before:** tables are joined by multiplying and adding (`Three.left`). **Open:** a reason for that; most of one is in the next section.

### Why tables are joined by adding (`Joining.lean`)

A relation is where a table reads `0`, and a table is linear in the pair at each port. Two rules say when relations that meet hold together:

* at one shared port, some value fits both. The added table reads `0` exactly then (`fits_iff`);
* when a second shared port closes a loop, the loop returns after two rounds and not after one, up to size, or goes nowhere. The added number is `0` exactly then (`loop_iff`).

Where a table reads `0` settles it up to one size, for any number of ports, and plain values are enough to see it (`settled_by_zeros`). So a table that obeys either rule is the added one
(`chain_forced`, `loop_forced`). The first rule alone does not do for two shared ports: it cannot tell the same relation twice from two that exclude each other
(`fit_is_blind`). The rule for a loop is derived in the next section.

### Why a loop that returns after two rounds reads `0` (`Closing.lean`)

Closing a loop leaves a table on the other ports. Assume that the table reads the same for two loops that differ only in what the values at a port on them are
called. Then:

* a loop is minus itself, renamed, exactly when it returns after two rounds and not one, or goes nowhere (`minus_iff_rounds`): the renaming exchanges its two answers;
* turning the pair at another port into minus itself turns both the loop and the reading into minus themselves, so such a loop reads `0` (`reads_zero`);
* so the table is the added one, up to a size (`closing_forced`), and the rule for loops follows unless closing leaves nothing (`loop_rule`).

What is left to assume is that relations are tables, linear in the pair at each port, and stay so when a loop is closed. There has to be at least one other port.

### The squared rule from chains of triangles (`Chains.lean`)

A graph of `+` and `×` **without loops** needs no assumption about tables. Say only that joined relations hold together when some value at the shared port fits both. Then every such graph
is a table, linear in the pair at each port, which reads `0` exactly where the relation holds (`tree_table`), and with one open port it settles one value or holds everywhere (`one_value`).
A loop is where that stops: `y × y = x` holds for squares only, and no table reads `0` exactly there (`loop_no_table`).

The three outcomes are chains, and joining them to a shared port closes no loop. So the squared rule follows from statements about plain values (`squared_rule_of_chains`,
`squared_rule_of_tree`): what the graph settles never occurs, exactly one of a value and its opposite occurs, renaming the values changes no odds if opposites stay opposites, and the
three outcomes have some odds and send no message. That such renamings are the turns and mirrors, and with it `p² + q²`, is derived (`keeps_iff`). The squared rule meets all of it
(`born_odds`, `born_asks`).

**The price:** ports hold real numbers, not only fractions. **Assumed:** that the three outcomes make up one question. The next section derives that.

### Why exactly one of the three outcomes occurs (`TwoAnswers.lean`)

Give the near end one more port `y`, and wire `r / z + s / y = 1 / x` with `x` the shared port (`fork`): one `+` and three `×`, no loop. Then ask two questions, each answered by a value
or its opposite:

| `y` | then `z` | the graph says | outcome |
|---|---|---|---|
| `1/0` | `1` | `x = 1/r` | 2 |
| `1/0` | `−1` | `x = −1/r` | 3 |
| `0` | `1/0` | `x = 0` | 1 |
| `0` | `0` | nothing: every `x` fits | never occurs |

So "exactly one of three" is "exactly one of a value and its opposite", used twice (`asks_of_forks`), and the squared rule follows (`squared_rule_of_two_answers`). No loop and no added
tables are used for it, as they are in `Joint.lean`.

**Assumed, besides `Odds` of `Chains.lean`:** a value found at a port acts as a port that holds it, and for each `r` between `0` and `1` there is *some* `s` for which asking at the near end
leaves the far end as it was. Which `s` is not put in: `r² + s² = 1` follows (`size_forced`). The squared rule meets all of it (`born_forks`).
Ports still hold real numbers. Why there is such an `s` is the subject of `Undoing.lean`, below.

### Three polarizers: the baseline of the probe model (`Polarizers.lean`)

One photon, one path, filters on the way. Turns add along the path. A filter reads the total turn since the last one, and stops the light or passes it aligned with itself, and the turn
starts again from there. What it does with a total is not put in: it is the squared rule of `Chains.lean`, under the assumptions stated there (`passes_eq`).

In steps of 30° the light that passes is a whole number of quarters, `4, 3, 1, 0, 1, 3, 4`, from the rule *next = current − previous* (`beat`, `passes_hand`). For any row of filters it is
counted in whole numbers (`through_eq`):

| filters after the first | light left |
|---|---|
| 90° | 0 of 4 (`one_turn`) |
| 30°, 60°, 90° | 27 of 64 (`three_turns`) |
| 60° | 1 of 4 |
| 30°, 60° | 9 of 16 (`stopping`) |
| 60°, 90° and 90°, 60° | 3 of 16 and 0 of 16 (`order_matters`) |

* If light carried its answers and filters only read them, one more filter could never let more through (`sorting_loses`).
* An entangled pair is the same path with a bend, with passing and stopping exchanged (`pair_eq`, `pair_hand`). CHSH is only the check at the end: `2 √2` (`chsh_check`).

**Assumed here, beyond `Chains.lean`:** light that passed a filter is aligned with it whatever came before, and the odds of filters in a row multiply (both in `through`).
`Filter.lean` derives both. **Open:** a reason for one outcome occurring at all.

### Where a filter keeps what it takes (`Filter.lean`)

`Polarizers.lean` assumes two things about filters: they realign the light whatever came before, and odds in a row multiply. Both are derived here, by giving the filter a record with two
answers and letting it meet the light in a step that can be undone. Assumed about the step: it is linear, light already aligned with the filter or its opposite stays as it is, and the
record comes to differ between those two. Then there is only one such step (`forced`):

* doing it twice undoes it (`step_twice`), and the sum of squares stays (`step_whole`);
* beside *passed*, the light is aligned with the filter whatever it was before (`realigned`), and what it was is in the two parts together (`nothing_lost`);
* the squared rule, used **once** on the whole table behind all the filters, gives what `through` gets filter by filter (`share_is_through`, `three`: 27 of 64);
* it is the record that does it: how far the two routes still act together is how alike the two records are (`record_does_it`). With no difference between them the filter might as
  well not be there (`no_record`).

Between filters at 0° and 90°, a device at 30° that only records lets 3/8 through (`only_recording`), and undone it lets nothing through again (`undone`).

`cott-ledger` finds the same step without squares or numbers for the light. With `a c = -c a` for the light, `r m = -m r` for the record, and the two not affecting each other,
`S = (1 + a + m - a m)/2` has `S^2 = 1`, `S a S = a`, `S r S = a r` and `S c S = c m`.

**Still assumed:** that the step is linear, that one of the answers occurs, and the squared rule, now once instead of at every filter.

### Only the match is a fact (`Matches.lean`)

A value is forced when the constraints leave only one that fits. So what is forced when a device writes down what the light did, and others read its note? Each reader gets a note of its own, and
flips it if the device's says *stopped*, so reading twice is undoing it. An answer **fits** when the table has a pair other than `0` beside it.

1. **After the light met the device, both answers fit**, exactly when the light was not already aligned with it or its opposite (`both_fit_iff`).
2. **With any number of readers, all of them agree and both answers still fit** (`fits_iff`, `match_forced`, `answer_not_forced`). A reader adds one unknown and one constraint, so reading never
   catches up: the match is forced, and what they match on is not.
3. **The light comes back exactly when every reading is undone** (`back_iff`). With filters at 0° and 90° and a device at 30° that then undoes its own step:

| Readings not undone | Light behind the filter at 90° |
|---|---|
| none | 0 |
| one or more | 3/8 (`left_over`) |

The device's own note is blank again either way (`note_blank`). By then it is too late for a reader to undo a reading, since there is nothing left to read (`too_late`). So what makes a note last is
not a special moment. It is a copy that was not undone.

**Assumed:** the step of `Filter.lean`, that readers read the device and not each other, and, for a share of light, the squared rule. **Known:** this is how records spread in ordinary quantum
mechanics (decoherence, the quantum eraser), and "only relations are facts" is close to Rovelli's relational reading. **Open:** why one sees only one of the answers.

### The number that leaves the far end alone (`Undoing.lean`)

`TwoAnswers.lean` needs *some* `s` for which its graph leaves the far end as it was. The filter step of `Filter.lean` supplies it. Allow three kinds of step on the light and one record: the light
meets the filter, the record is renamed by a turn, and the two trade places. Each can be undone by such steps (`undo`) and keeps the sum of squares (`steps_whole`).

* **The graph is three meetings** (`built`): the light meets the filter, meets it again with the record renamed, and then the record acts as a filter on the light.
* **It leaves the far end as it was exactly when it is made of such steps** (`quiet_iff`).

So "for each `r` some `s`" can be replaced by a statement that names no number: a step at the near end that can be undone leaves the far end as it was (`Quiet`). The squared rule follows
(`squared_rule_of_undoing`) and meets it (`born_quiet`).

**The price:** a step acts on a table, and turning the record adds its entries, so adding is back in what a step is. `Quiet` is assumed here, and derived in the next section.

### Why nothing done at the near end reaches the far end (`EitherOrder.lean`)

The two ends do not touch, so which is asked first is not a fact. Ask the far end first: it gives `v` as often as when nothing else is asked, since nothing else has happened. Then make the
step at the near end, where each port gives exactly one of a value and its opposite. Adding up what the near end can give returns what the far end gave alone (`asked_of_order`). So `Quiet`
follows (`quiet_of_order`), and the squared rule with it (`squared_rule_of_order`).

That the step can be undone is not what keeps the far end as it was. It is what lets the two orders agree: for the graph of `TwoAnswers.lean` they agree exactly when it is made of steps that
can be undone (`order_iff`). The squared rule meets the assumption (`born_either`).

This is the usual reason in physics for sending no messages. But given the rest it says the same as `Quiet`, so it is hardly a plainer reason. The next section gives one.

### Which end was asked first (`Histories.lean`)

"The order is not a fact" and "the far end stays as it was" say the same (`either_iff_quiet`). So the order needs a reason of its own. Give a port that is asked a recorder, one more piece of graph
that holds the same value. Then asking the near end first and asking the far end first are two ways to build a graph, and **both graphs say the same** (`same_graph`). Two statements are then enough
for `Quiet` (`quiet_of_written`) and the squared rule (`squared_rule_of_written`):

* **What is written is not changed by what comes later.** This speaks only about the far end asked first.
* **The odds belong to what the graph says**, not to how it was built.

Neither is enough alone. With a wrong `s` each order can have odds that are in order by themselves (`near_first_alone`, `near_first_found`, `far_first_alone`), but they differ, and the far end is
tilted when it is asked second (`tilted`). The squared rule meets both (`born_written`).

CHSH follows from the same list, with no squared rule in it: `2 √2` (`chsh_of_written`).

**Open:** why the odds belong to what the graph says. A theory with a hidden order that never shows in the odds is not ruled out.

### What a loop reaches and a tree does not (`Reach.lean`)

A graph of `+` and `×` **without loops** never leaves the numbers put in. Fill its ports from a field and look for its answers in any larger field: if it says anything, it settles one
value, and that is one of the smaller field (`tree_stays`). So a tree over all the fractions that fits `i` fits everything (`tree_never`).

**One loop leaves.** Let one `+` and one `×` share two ports, `x + y = s` and `x × y = p`:

| `s`, `p` | `x` |
|---|---|
| 0, 1 | `i` or `−i` (`loop_i`), no fraction (`loop_i_rat`) |
| 4, 2 | `2 + √2` or `2 − √2` (`loop_root`), no fraction (`loop_root_rat`) |
| 1, 1 | a sixth of a turn (`loop_sixth`) |
| 5, 6 | `2` or `3` (`loop_five_six`): a loop need not leave |

`loop_not_tree` has both halves in one statement, with nothing but `0` and `1` in the loop. The recipes that such loops give are in the next section.

**Known:** a loop is an equation, and its solutions can lie outside the field. **Not proved here:** that finite graphs reach every algebraic number and nothing else.

### Switching from one probe to another (`Probes.lean`)

A probe is a node, and it sees a value at another node by bringing it along a walk of links. A link is an invertible table of two by two, a step past `+` and `×`. Loops need not close.

**The rule:** to change probes, name a walk between them and carry everything along it (`switch`). Two changes in a row are one change along both walks (`switch_twice`). Going back another
way leaves a loop (`back_again`), and every probe sees the same loop up to names (`loop_seen`).

* **Matches** along a named walk agree for all probes, whatever the loops do (`match_agree`).
* **Odds** need to know which value is the opposite. All links can agree on that exactly when, at each node, there is an opposite that every loop keeps (`opposites_iff`). Then all probes find the
  same odds along the same walk (`odds_agree`).
* **Two walks** give the same odds for all values only if their steps are the same up to size (`same_walk_iff`). So probes that each bring both things to themselves can disagree (`through_probe`).

**A loop chooses the opposite, or forbids it.** For one `+` and one `×` that share two ports, `x + y = s` and `x × y = p`:

| `s`, `p` | what fits | opposites the loop keeps |
|---|---|---|
| 0, 1 | no ordinary number; it gives `i` | exactly one, `p/q ↦ −q/p`, and the loop is that step itself (`zero_one`) |
| `s² < 4 p` | no ordinary number | exactly one (`sum_product_chooses`) |
| 5, 6 | `2` and `3` | none (`five_six`) |

In general, a loop that no ordinary number fits keeps exactly one (`loop_chooses`). One that some number fits keeps none, unless it leaves every value alone or its two routes add to `0`
(`loop_forbids`). On three nodes, an open loop of the first kind is one that all probes can live with (`open_but_agreed`), and one of the last kind is not (`open_and_refused`).

**What this does not do.** It does not give the squared rule: any rule that depends only on the share of squares passes as well (`any_rule`). The agreement that forces the square is between the two
ends, whichever is asked first (`EitherOrder.lean`).

**Open:** why a graph would contain only loops that keep one opposite. Which loops those can be is next.

### Which loops can share a port (`OnePort.lean`)

If all probes are to agree on odds, every loop at a port has to keep the same opposite. A loop is `x + y = s` and `x × y = p`.

**With real numbers there is almost no room.** Two different loops never share a port, except the pair `s, p` and `0, −p` (`real_share`, `real_exception`). More generally, all turns that keep one
opposite are about one axis, so their order does not matter (`turns_commute`).

**With complex numbers there is.** The opposite now has a `conj` in it, because every plain table has a value that is its own opposite (`table_fails`). Each opposite is given by a number `z` inside a
disc of radius `√R` (`shape`), and a loop keeps those with `|p| = R` and `s = −(z + p z̄ / R)`, which is a chord of the disc (`keeps_iff`). So loops share a port when their chords meet.

* While `s` and `p` are real, `i` in the ports changes nothing (`still_strict`).
* `0` and `1` are enough to get further. Their loop gives `i`, and a tree over it gives `s = 2/(2 − i)` and `p = (2 + i)/(2 − i)`. That loop shares a port with the loop of `1` and `1`
  (`share_example`), the order of the two matters (`order_matters`), and the first never comes back to where it started (`never_back`).

This is about opposites only. The next section puts the two loops in one graph.

### One whole graph (`OneGraph.lean`)

One graph with everything in it: the loop of `0` and `1`, the tree that makes `s` and `p` from its answer, and the two loops at one port. A constraint is a link only once its third port is held, and a
value found at a port acts as a port that holds it. So the first loop is asked, and its answer, `i` or `−i`, makes the rest into links.

* **Opposites pass.** Every node has one and all links agree, for either answer (`opposites_everywhere`). The two answers are each other's opposites (`answers_opposite`), as for any loop that keeps an
  opposite (`fits_opposite`).
* **Values fail.** No value at the shared port fits both loops (`nothing_fits`), and that holds for any two different loops that keep one opposite (`no_common`). Steps that keep one opposite and one
  value can always be made in either order (`one_value_one_axis`).

So a graph that holds together never has turns about two axes at a port, and they cannot be the reason for `i`. Two such loops are two questions about one port that cannot both have an answer.

**What survives is simpler.** With real numbers, a loop that keeps an opposite and that some value fits leaves every value alone, or its two routes add to `0` (`real_closed`). So with real ports, if a
graph holds together and its probes agree on odds, it has no other open loops. One such loop is enough to need `i`, and with `i` it has two answers, each other's opposites (`one_loop_fine`).

**Open:** why a graph would have an open loop at all. Mirrors are the exception with real numbers, and the next section says what they are.

### Whether a loop asks what a filter asks (`LoopAsks.lean`)

For ports that hold real numbers and the usual opposite, `p/q ↦ −q/p`.

* **The questions are the same.** Each direction `v` has a loop that keeps the opposite and that `v` and its opposite fit, the mirror at `v` (`mirror_keeps`, `mirror_fits`). There is no other, except
  loops that leave every value alone (`only_mirrors`).
* **One `+` and one `×` are not enough.** They give only the direction of `1` and `−1` (`one_each`). Three constraints give every direction (`three_constraints`), except that of `0` and `1/0`, which is
  `x ↦ −x` (`axis`).
* **The odds are the same** if it does not matter which end is asked first, an answer acts as a port that holds it, and exactly one answer occurs (`same_odds`). It uses the squared rule for filters and
  its assumptions. The squared rule meets all of it (`met`).
* **A loop is not a whole filter.** A filter's step is a mirror and a record, which stays for one answer and flips for the other (`filter_is_mirror`). The mirror is the question. Without the record, going
  round twice undoes it (`mirror_twice`) and nothing is measured.

**Open:** why a loop has odds at all; and the same for ports that hold `i`. The next section builds the record.

### Whether `+` and `×` can build the record (`Record.lean`)

* **A filter that meets the light with an unused record is one `×`** (`filter_is_times`). In another direction it is the same `×` with its ports renamed. `+` and `×` make every renaming that can be undone
  (`rename`, `filter_graph`). A filter put behind a graph without loops closes none (`filter_behind`).
* **That `×` gives the squared rule** (`squared_rule_of_times`). Asked for the same `k` at both small ports, it leaves `k²`, `1/k²` or `−1`, which are the three outcomes of `Chains.lean` after an eighth of
  a turn (`asks_of_times`). `WrittenTimes` lists what is assumed. It follows from `Written` (`times_of_written`), and has no filter steps, no tables and no number `s`. CHSH follows too
  (`chsh_of_written_times`).
* **Plain `y + z = v` cannot be asked in this way**, if `×` can (`no_plus`). With other numbers it can, as the next section shows.
* **A record used twice is a loop.** The step on any light and any record is a graph without loops (`step_graph`). Two of them joined at both ports do not undo each other if all that counts is that some values
  fit (`not_undone`). They do if a loop counts as nothing when it returns after two rounds and not one (`undone_by_rounds`).

### Which graphs can be asked (`Askable.lean`)

For graphs without loops with one far port and two near ones, given the squared rule.

* **A graph can be asked exactly when it keeps the sum of squares**, up to one size (`asked_iff`). How often each answer occurs is not put in.
* **`a y + b z = v` can be asked exactly when `a² + b² = 1`** (`weighted_iff`), and there is such a graph for any `a` and `b` that are not `0` (`weighted`).
* **Opposites decide, not the shape.** Some renaming of the far end makes a graph askable, unless it rules out a value there by itself (`made_askable`, `asked_renamed`).
* **Askable graphs grow** (`grows`). Joined behind a graph without loops, the two new ports carry the squares of the port they took the place of.

The test speaks of squares, so it cannot stand in for the assumption that `×` can be asked. That one gives the squared rule, and the rule then sorts the other graphs.

**Open:** why a graph would form at all. The next section closes loops.

### When a join closes a loop (`ClosedLoops.lean`)

Two graphs, each with a far port and two near ones, are joined at both near ports. Two ports stay open. The loop is read by the rule of `Joining.lean`: nothing, when it returns after two rounds and not one.

* **From outside it is one link** (`closed_is_link`), unless it settles a value. A link can be asked exactly when it keeps opposites (`link_iff`).
* **That the links inside keep opposites is not enough** (`turned_iff`). Two `×` with a turn in each link keep them only if one of the products `c c'` and `s s'` is `0` and the other is not. With an eighth of a
  turn in both, the far end is settled (`eighths_settle`).
* **Closing can only lose** (`only_less`). Two plain `×` lose nothing, and one turn leaves `cos²` of it (`one_turn`).
* **Four ways to join two ports** lose nothing together (`four_ways`).
* Read as "some values fit", the loop of two plain `×` says nothing (`fits_nothing`).

The next two sections show that the shares of the four ways are odds. **Open:** the same for ports that hold `i`.

### How often two ports join in each way (`FourWays.lean`)

* **The four ways are the answers of a filter's step.** One port is the light and one the record. Ask the record for `1/0` or `0` and the light for `1` or `−1` (`same_way`, `mirror_way`, `crossed_way`, `opposite_way`).
  Between two separate graphs this closes no loop, and with either far end given it is a graph without loops (`with_record`, `with_light`).
* **The odds are forced** (`ways_forced`): each way a quarter of the time (`quarter`), and for given far ends its share of the squares.
* **The far ends are then related though they never met** (`never_met`). This is entanglement swapping, for real numbers.
* **Undisturbed far ends do not settle it** (`far_not_enough`). That the second question can be chosen freely after the first answer does.

**Assumed** on top of the squared rule: that the step can be asked with a record in use, and that either far end can be asked first (`JoinAsked`). The squares meet it (`met`).

**Open:** which way occurs. The next section has ports that are connected already.

### How often a loop closes in each way (`ClosingOdds.lean`)

* **Any two open ports of a graph answer by the squares** (`two_ports`), if either can be asked first. The odds at one given the other are the squared rule for one port, and the two sets fit together in one way
  only. No far end is needed, and how often a port gives a value when asked first is not put in.
* **So a loop closes in each of the four ways by its share** (`closing`). The loop is read by the rule of two rounds (`joined_iff`).
* **A turn by `θ` in the loop** closes it the same way with `cos² θ` and the opposite way with `sin² θ`, and never as a mirror (`turn_closes`). Only the whole turn counts (`whole_turn`). Half a turn changes nothing.
* The far end keeps its sum of squares (`far_quiet`), and the squares meet the assumptions (`two_met`).

These are the odds of ordinary quantum mechanics. **Open:** ports that hold `i`.

### Two routes, and what lies between them (`TwoRoutes.lean`)

Light meets a filter twice, with one record. In between it is on two routes, and the two meetings close a loop.

* **The routes add** (`routes_add`). This is what the rule of two rounds comes to.
* **With real numbers they can differ only by a sign** (`only_sign`), if opposites stay opposites.
* **A sign between them decides what can come out** (`between_decides`): light at `1` comes out at `1` always without it, and never with it. On both routes it changes nothing (`both_routes`), and one loop cannot tell
  that it is there (`one_loop_blind`).
* **A record of the route hides it** (`kept_hides`). Asked together with that record it shows again (`asked_together`).

These too are the odds of ordinary quantum mechanics. **Open:** what would put such a sign there. The next section uses it for a decay.

### The simplest decay (`Decay.lean`)

The atom is one port. In each tick its pair turns, and a filter with an unused record asks whether it is still there. The end can be reached by two routes, with a sign on one of them or not.

* **The turns of the two routes add, and the sign turns one of them round** (`two_routes_turn`).
* **The records make it a decay.** Watched, the same share is left in each tick (`still_eq`, `runs_down`). Not watched, it swings back (`swings_back`). Asking half as often makes it go faster (`watching_slows`).
* **The sign slows it** (`between_slows`), and with equal routes it never decays (`never_decays`).
* **With more ends** the sign changes the total pull by `4 Σ a k * b k` (`pull_change`). If that is `0` the speed stays (`same_speed`), and only where it goes can change (`other_end`). If the route is recorded the sign does
  nothing (`recorded`).

**Put in by hand:** the turn in a tick, the strengths of the routes, the sign, and for more ends the squared rule for more than two answers. **Open:** whether the graph says where such a sign can be. The next section says how often one forms.

### What a loop leaves behind when it closes (`LeftBehind.lean`)

* **A closing does not leave a `−1`**: the sign of one link is not a fact (`sign_free`).
* **It leaves nothing or one of three kinds**, the mirror, the crossed mirror or the opposite. Taking one kind round another gives `−1` (`round_other`, `minus_iff`), whatever signs and sizes the links have (`round_free`). Past another
  kind, on the one side and on the other, the two routes cancel (`routes_cancel`).
* **Two alike are nothing, two that differ are the third** (`combine`).
* **In a ring without a turn the last closing has no choice** (`last_forced`). All together are nothing (`none_left`), so one is never left alone (`never_alone`). With a turn by `θ` in it an opposite is left with `sin² θ`.

Known: they multiply as the particles of the toric code. On a grid of joins one kind forms lines and another is points, and with turns in the links the lines can end ([`tools/join-grid`](../tools/join-grid/README.md), a program and not a proof). **Open:** what they cost, and whether they move.

### When a record can be replaced by a fresh one (`RecordReuse.lean`, `ReuseRule.lean`)

A question from Richard Goodman (Apoth3osis). A signal meets records A, B, A, B, with turns in between. Can the third meeting use a fresh record?

* **Of the four kinds, only the opposite is left alone by every turn** (`turn_opposite`). It is also the one number that a reference adds to what the signal alone can show (`jointly_iff`).
* **It gets through as a product, one factor for each record** (`opposite_eq`): `0` for a record met once, `p² − q²` for one met twice with the turn `(p, q)` in between. The signal's own turns and the order of the meetings do not matter.
* **So if the signal alone shows nothing, A can be retired exactly when its own turn or B's is an eighth** (`retire_iff`). When the signal alone shows nothing is five products (`alone_iff`).

**For any circuit there is a program that decides it, and it is proved right** (`Retire.lean`, `RetireProof.lean`, [`tools/record-reuse`](../tools/record-reuse/README.md)). It asks about the last meeting with A, however often and in whichever order the records are met. It follows a test back from the end, and only the difference of the two circuits: at the last meeting with A, the terms that flip the signal. It lists no histories.
Its work doubles with each record that is open at once, and does not depend on the length otherwise, apart from the size of the numbers.

**The same for complex gates** (`RetireGates.lean`, `RetireGatesProof.lean`): `H`, `S`, `T` and the others of a circuit designer, with `CX` between any two wires. There the signal alone shows all that a reference can (`jointly_alone`), so "only with a reference" belongs to real tests.

**Open:** whether that doubling can be avoided. For three meetings, the joint number seems to depend only on the signal's turns between the first two meetings with A (seen in numbers, not proved).

### What could set the size of a turn (`TurnSize.lean`)

A turn in the links decides how many lines end on such a grid. Nothing here fixes it.

* **One or two constraints make no small turn** (`two_constraints`): nothing, a quarter, or a mirror.
* **Three make any** (`three_constraints`): `+ c`, `×` with `−(1 + c²)`, `+ c`. With a whole number `k` the pair turns by `1` in `k` (`whole_turn`), so whole numbers give a ladder of turns. It has no smallest step (`no_smallest`).
* **Round a hexagon the turns cancel** (`round_hexagon`), and for every turn between nothing and an eighth some values fit the whole grid (`holds_together`).

Counting every graph once does make some more likely than others: about 91% a quarter and 9% an eighth, for links of this form ([`tools/join-grid`](../tools/join-grid/README.md), a program and not a proof). That does not carry over to links of every form: among all links without loops that keep opposites, about 0.09% turn by an eighth, and most of the rest do nothing or are a mirror. Counted as whole grids by the squared rule, links of the four ways then leave no open hexagon, and eighths stay as rare defects. **Open:** links with loops, and why links that do not keep opposites would not occur.

### What a joined graph hides (`HiddenTurns.lean`)

The number for a graph of `×` nodes is a sum over one side per node of the product of its links, as if every join had closed as "same". Ports hold real numbers.

* **An open loop makes it 0** (`open_loop`): a loop with an odd number of crossed mirrors and opposites, in any graph.
* **Where a turn sits cannot be seen** (`hidden`). If links of the four ways join all the nodes, open ports see one pattern of sides and its flip, equally strong, whatever turns the other links hold.
* **For eighths not even the number depends on it** (`hidden_eighths`): its square is `(1/2)ⁿ` for `n` of them, or 0. So two do not affect each other.

A line of eighths that cuts the graph in two does show ([`tools/join-grid`](../tools/join-grid/README.md), a program). If the joins close freely, their ways tell where an eighth is half the time, and a decay feels it only if it goes by those ways and through that link (the same programs). Light that comes after the joins have closed feels it in any case; only light that went through the whole link before does not. The next section says where its record goes.

### Where the record is when light passes (`Passing.lean`)

Light meets a port by one `×`, so the port it meets is the record. Ports hold real numbers.

* **A mirror on one port of a join is a full record** (`one_port`). **On both ports it cancels**, and a sign is left that the way of the join fixes (`both_ports`).
* **Only the mirror, or nothing, passes a `×` node without leaving a record there**, up to size (`passes_iff`).
* **So a mark travels** (`travels`): along a walk through links of the four ways it is left only at the two ends. Two walks with the same ends agree in sign (`two_walks`), so a `−1` between routes needs a turn in a link.

The whole loop, other marks and extra records are a program ([`tools/join-grid`](../tools/join-grid/README.md)). **Assumed:** the light meets each port on its way once, with the same mark, and nothing else records the route. Why its mark would be the mirror is next.

### Why light's mark would be the mirror (`OnlyMirror.lean`)

Light takes a route: in by one port of a `×` and out by another. Marks keep sizes, and ports hold real numbers.

* **The mirror is the only mark that leaves no record at the node** (`only_mirror`), apart from nothing. The two marks are not assumed to be the same.
* **Nothing crosses a `+`** (`plus_stops`), and **the crossed mirror needs all three ports of a `×`** (`three_ports`).
* **A mirror whose axis is turned by `a` keeps `cos² 2a` at each node** (`kept`).
* **Once the joins have closed, all four ways cancel on both ports of a join, and no other mark does** (`cancels_iff`).

So in a finished graph the crossed mirror leaves no record either. Each loop then gives it a sign that is random from loop to loop ([`tools/join-grid`](../tools/join-grid/README.md), a program).

### When light comes, and by how many routes (`ManyRoutes.lean`)

* **When it comes makes no difference** (`any_time`). Whatever two ports hold, light that marks both before they join leaves each way of closing its number, times the sign that it would have met afterwards. So the record that a crossed mirror leaves at a node is undone by the joins, and a growing graph does not rule it out.
* **With a random sign on every link, `N` routes have strength `N` on average** (`random_signs`). Routes that agree have `N²` (`agree`). So light with the crossed mirror is weaker by the number of its routes.

Grids are a program ([`tools/join-grid`](../tools/join-grid/README.md)). **Assumed:** light takes all routes with equal strength, and the signs of links are independent. **Open:** whether the graph itself fixes how light divides at a node.

### Recipes (`Openings.lean`, `Couplings.lean`, `Grids.lean`, `Flip.lean`)

Which known structures have the smallest constructions? Ordinary arithmetic is borrowed. A recipe is a rule with a
few closings, and at the smallest sizes *every* recipe is listed, not only the good ones. The names given to
results in the lists (`Double`, `Four`) are their real forms by the standard classification, through the signs of
`s² - 4p` and `twist`. For `Four` it is proved (`Kinds.lean`), and for `Double` it is not. The counts of the lists are.

**Open one pair with sum `s` and product `p`.** From `0` and `1` there are four recipes, all proved:

| sum, product | result | size of `x + y a` (`Opening.size`) |
|---|---|---|
| 0, 1 | quarter turn, Gaussian integers (`quarter_turn`) | `x² + y²` |
| 1, 1 | sixth of a turn, Eisenstein integers (`sixth_turn`) | `x² + xy + y²` |
| 1, 0 | split numbers, two separate worlds (`separate`) | `x (x + y)` |
| 0, 0 | dual numbers, a null value (`null`) | `x²` |

* The two turns together give a twelfth of a turn, so `ℤ[ζ₁₂]` (`twelfth_turn`).
* **Open a second, commuting pair**: 64 recipes, of which 34 give the tessarines (`doubles_count`).
* **Open a second pair that need not commute**, with the product `a * b` as a side of a third pair whose sum is
  chosen (`Coupled`): 32 recipes, 8 quaternions, 15 two by two matrices, 9 degenerate (`fours_count`). The
  recipe fixes the square of `a b - b a` (`twist_sq`). Quaternion units are `(0,1), (0,1)`, third sum `0`
  (`quaternion_anticommute`). A fermion is `(0,0), (0,0)`, third sum `1` (`fermion_iff`). With a third sum of `2`,
  `(0,1), (1,1)` generates `SL(2, ℤ)` (`modular_generates`).

**What any such recipe makes** (`Kinds.lean`). The five closings can be any values, not only `0` and `1`.

* **Every recipe makes something, and nothing collapses** (`Joined`, `coupled`). It has four independent parts, `1`, `a`, `b` and `a * b`, over any
  commutative ring, and nothing more in it than the recipe says (`lift`).
* **Sizes multiply** (`size_mul`), and exchanging all sides turns the order round (`mirror_mul`).
* **Every size but that of `0` is positive exactly when `s² < 4p` and the twist is below `0`** (`positive_iff`), in any ordered field. This is the
  test `everyDirectionTurns` in `cott-ledger`. What has a size that is not `0` can be undone (`undone`).
* **Over the real numbers there are three kinds**, and `Four.of` names them rightly for all whole recipes (`named`): the quaternions, the two by two
  matrices, and, where the twist is `0`, those with a part that is lost between any two of itself. That part is how far `a * b` is from
  `b * a` (`loses_of`, `gap_eq`). This is known (quaternion algebras).
* **Over the fractions a recipe can undo more than its name says** (`undone_unturned`). With `a * a = 2`, `b * b = 3` and `a * b = -(b * a)`, not every
  direction turns, and over the real numbers it makes matrices. Yet every value but `0`, in fractions, can be undone.

**Three foundations** (`Minkowski.lean`). Couple two of them, `a` and `b`, by `0`, and let the third, `c`, commute with both. The
first two are the quaternions, and `c` with either is the tessarines (`tessarines`).

* `c a`, `c b` and `c a b` square to `1`, and no two commute (`Trio.boosts`). An event `T + X(c a) + Y(c b) + Z(c a b)` times
  its mirror is `T² - X² - Y² - Z²` (`event_mirror`).
* **Exchange the sides of all three and read backwards: exactly the events are unchanged** (`Biq.flip_iff`). `A · A†` moves
  events to events and scales the form (`Biq.move_event`, `Biq.move_form`). `2 + c a b` is a boost (`Biq.boost`).
* **Of the eight ways to couple three by `0` or let them commute, only the three with one coupled pair have such units**
  among the products of their sides (`boosts_iff`). With two or three coupled pairs a commuting unit squares to `1`
  (`two_coupled`, `three_coupled`). Two division rings side by side have no two such units at all (`no_boosts`).

These are the biquaternions, which are known. Exchanging and reading backwards is one of several mirrors. Exchanging alone
keeps `1`, `a b`, `c a` and `c b`, whose form has two signs of each kind (by hand).

**Open every node into its neighbours.**

* In a chain, the result closes after six steps, by either operation (`chain_six`, `chain_six_add`).
* In a grid with both openings read alike, it holds every sum of a left-moving and a right-moving shape
  (`wave_add`). That these are all the solutions is not proved.
* In a grid with the openings read opposite ways, `{a, b} & {c, d} = x` with the same choice at every node, every value is its own opposite
  (`crossed_self_opposite`). The integers allow only zeros (`crossed_int`). Bits allow a grid that is not all zeros
  (`bitGrid_crossed`), and four values allow one with no zeros (`turnGrid_crossed`).

**Swap `+` and `*`.**

| structure | under the swap |
|---|---|
| any ring with more than one element | never the same (`ring_not_flippable`) |
| logic, "or" and "and" | the same, through "not" (`logic_flippable`) |
| chains | the same, by one proof |
| crossed grids | the same, turned on their side (`crossed_flip`) |
| one opening, exchanging its two closings | quarter turn becomes split numbers, which are different (`quarter_flip_ne`); `(0,0)` and `(1,1)` stay |

### Choosing once, or at every node (`Choices.lean`)

`{a, b} & {c, d} = x` says one node opens two ways and the two are opposite, not which is which. On a grid the choice
can be made once for all nodes (`Crossed`) or separately at each (`Loose`).

* **Once.** This is `+` along one direction and `*` along the other, with one unknown name for the whole grid. One
  node that reads only one way settles it (`Crossed.anchored`). Among numbers where only `0` divides `0`, a grid that
  is not empty always has such a node (`crossed_one_way`), so it needs no separate anchor.
* **At every node.** The limit to bits is gone: every number but `0` appears on some grid (`loose_any`). Two equal
  columns can stand alone among zeros (`strip_loose`, `ones_loose`). On the strip the row must close by `+`, just
  outside it by `*` (`strip_forces`), so the strip is where the reading changes.
* **Nothing starts or stops.** On a loose grid the values that are not `0` go on for ever (`loose_unending`).
* Counted by a script, not proved: on wrapped grids of 4 by 4 and 5 by 4 with values `0, 1`, and 3 by 3 and 3 by 4 with
  values `-1, 0, 1`, the only loose grids are the empty one and single straight strips.

### Found while formalizing

* **In a tree the foundation is a fact about a reading, not about the graph.** It speaks of `{a, b}` around void
  and around unit, which are two nodes, so a `Graph` holds two copies with equal labels. This is why `Net` was
  added.
* **A perspective need not collapse any two values.** `1 + 2 = 3` shows three (`int_no_collapse`). What a
  perspective always settles is which operation each partition has.

### Open

* The trade tells `split` from `polarize` by scaling. Is there a form of that with no numbers in it?
* Join `Standing.lean` and `Bank.lean`: a graph whose openings are transactions, where standing on a node shows
  its own entry and closing fixes the total of the rest.
* With standing instead of values, "sharing a pair forces opposite readings" (`way_of_shared`) no longer follows.
  How `split` and `polarize` are told apart has to be found again.
* Is undoing an operation (`Cancellative`) part of the algebra? `split` and `polarize` are openings, and the
  shape forces the foundation only if closing loses nothing. It excludes ordinary multiplication by `0`.
* Numbers as rounds of `split` are still stated on the tree. On a `Net` they should be walks round the loop.
* What carries over between two perspectives on one graph, beyond the graph and its links?
* Copying identifies nodes: `c` is one node before and many after. Can the choice of copying be stated as a
  collapse, and does anything about perspectives favour it over `Count.twisted`?
* Which rules on the two closings force `*` to be ordinary multiplication? Distributivity with a neutral round is enough.
  `Wires.lean` states it as "the order of closing does not matter". `Steps.lean` needs it only for single steps.
  Can that be derived rather than assumed?
* `Core.lean` describes opening inside a field that already has the answers. `Wires.lean` builds two cases as graphs on
  two lines. Do the same for any sum and product.
* One base for each prime should give every positive fraction an exact address, with no limits. Only base two is done.
* No finite graph of `+`, `*` and branch should be the whole real logarithm, by the Tarski-Seidenberg theorem. Not proved here.
* The rows allow both signs of a root. Can those signs serve as weights that cancel?
* Do strips on a loose grid ever turn, cross or meet on larger grids?
* Larger recipes: three openings, and couplings under the swap. What are the smallest recipes for four-dimensional
  spacetime and for a field of fermions, and how many unwanted structures are as small?
* Whether any graph has readings that cannot be merged into one, which is what a quantum-like version needs.

## From CottLean

Nothing is imported. It departs from the specification throughout: void and unit are only neutral values, void
is not assumed to absorb, and no law links the two operations.

## Files

| file | what it proves |
|---|---|
| `Graph.lean` | operations, readings, graphs and labelled graphs; the names of the operations are relative and pairs are unordered |
| `Foundation.lean` | the foundation as two sides, and value pairs as its special case; the four opening rules; the sides are not neutral; when an opening can be seen; numbers as rounds of `split` |
| `Models.lean` | the clock, where `a * a = -1` fails; ordinary arithmetic, where it holds; no foundation pair in the integers; when a value determines the operation |
| `Shared.lean` | graphs with shared nodes and perspectives on them; sharing a pair forces opposite readings; the foundation as a shape, what it forces when operations can be undone, and how ordinary arithmetic loosens it |
| `Meaningful.lean` | a graph judged by all its perspectives: any number of nodes can share a pair with every distinction seen from somewhere, though from three on no one perspective shows them all |
| `Standing.lean` | a perspective as a node to stand on; what looks alike from there; which of the foundation's two distinctions each standpoint sees |
| `Bank.lean` | transactions that add to zero; what an account sees, what it can be sure of, and what stays hidden |
| `Exchange.lean` | a trade read as movement and as a rate; the same two sides cancel both ways; what each reading shows and hides |
| `Sides.lean` | the earlier results asked again for sides: the integers, `a * a = -1`, and what the shape forces |
| `Naturals.lean` | natural numbers as graphs, with nothing borrowed but finite construction; the Peano axioms and laws; distributivity is copying, and copying is a choice |
| `TwoSided.lean` | numbers on two sides, closed by `+` or by `*`: negatives and reciprocals as one construction |
| `Rationals.lean` | the integers and rationals built from graphs; the field; pooling against adding; the comparison with `ℚ` |
| `Core.lean` | one relation, a pair and its two closings, used three ways: closing, completing, opening; exactly what each reaches from void and unit |
| `Wires.lean` | graphs of `+`, `*` and branch; numbers, fractions, `i` and a square root of `2` without `*`; what links `*` to `+` |
| `Logs.lean` | one graph run with `+` and with `*`; the mirror; the logarithm at every fraction, its law, and its gaps in base two |
| `Trunk.lean` | bases counted out from unit; which bases share a branch; one first base for every number |
| `NullPair.lean` | every whole sum and product opened inside one null pair |
| `Order.lean` | powers ordered by counting; order as a graph that can or cannot be completed |
| `Steps.lean` | induction from any node; the linking rule from single steps |
| `Pairs.lean` | graphs run with any pair of operations; carrying across; power sums, the logarithm's base, `max`, the geometric mean and the quadratic products |
| `Mirror.lean` | `+` with the parallel sum: every positive fraction; multiplication as a graph, negatives and void included; what that relies on |
| `Powers.lean` | two related operations as one structure; the graphs with `*` and `^`; void and unit exchanged |
| `Spiral.lean` | directions as unreduced pairs; the spiral of `1/1`; full turns counted two ways; the twist of the square root round zero |
| `Squares.lean` | two coupled pairs: a square of half turns twists whichever way they go; once round, twice round, and undoing it |
| `MagicSquare.lean` | two coupled systems side by side; nine steps in six commuting lines, and no values for all of them |
| `Undrawn.lean` | closings that do not hold, and the distinctions missing from them; the drift of a loop; a dipole |
| `Loops.lean` | the trip round a loop, its code, the drift, starting elsewhere and going backwards; an answer that cannot be reached |
| `Laws.lean` | the grid of all expressions, followed without laws; a law that fails, and what is missing from it |
| `Minkowski.lean` | three foundations: one time and three of space, events as what does not depend on the sides, and all eight ways to fit three |
| `PowerNode.lean` | `^` as a relation: close, root and log; every root and logarithm; opening comes free |
| `Residue.lean` | a value and what cancelled, for fractions and differences; how residues combine; undoing; `^` from one to the other |
| `ZeroPower.lean` | `0` raised to `0/0`: how it broke before; what bare pairs forget; counting the zeros that were multiplied |
| `Erasing.lean` | values in which `x - x` erases, beside a list of what cancelled; adding that can be undone; why `2 = 1` does not come back |
| `Memory.lean` | fractions with zeros above and below, under `+` and `*`; what is left when amounts cancel; what a pair remembers |
| `Ledger.lean` | entries kept as written, and answers as what fits the lines they rest on; contradictions stay put; growing; exchanging sides; books that cannot fail |
| `LedgerMemory.lean` | the ledger read with memories: the values are the ordinary ones, and `x - x` keeps `x` |
| `Ones.lean` | ones that count: dividing one at a time, where ones that cancel land, and what can be undone |
| `Opened.lean` | a new pair disturbs nothing and says no more than its closings; every book without division or a round of definitions fits; what no numbers repair |
| `Kept.lean` | a loop of any degree kept as a new value; when it cannot be; telling its values apart, and dividing by them |
| `Divided.lean` | loops that divide by what they ask for; every single loop has an answer |
| `Mutual.lean` | unknowns defined through each other; kept exactly when they do not make `1`; the same as having complex values |
| `Slopes.lean` | one line moved and the others followed as series; that there is exactly one way; the rule for each next part; what happens where two sides meet |
| `SlopesReal.lean` | the same with real functions: that they exist, and that their derivatives are what the series says |
| `Measured.lean` | measurements beside a ledger: what can be measured, what then agrees, what is not touched, and how the sides of a pair come to be told apart |
| `Compared.lean` | what is above what: sums of facts that cancel, answers from both sides, and that nothing is missed without products |
| `Tables.lean` | the polynomial of a table: that a value is a zero of it, and that the rounds of Faddeev and LeVerrier work it out |
| `Exact.lean` | comparing exactly: the smallest gap, bounds that round outwards and close in, and that the comparison ends and is right |
| `Sturm.lean` | Sturm's theorem, for lists of remainders of any size above `0`, repeated zeros included |
| `RealRoots.lean` | finding every real zero by those signs: going out, cutting and narrowing, that each ends and is right |
| `Counts.lean` | comparing by how many of each base, one method for `+` and `*`; bases that share no factor, found without factoring; when products of fractional powers are the same, and which is greater |
| `HalfTurns.lean` | powers of negative and imaginary numbers; which laws clash, and why none do if turns are counted; `i^i` |
| `Whole.lean` | a pair seen in two views: if its whole is the same in both, weights are squares |
| `Ports.lean` | `+` and `×` as nodes with three ports: steps past them, loops that close with a minus sign, no third direction, and a shared port as an entangled pair |
| `Joint.lean` | a question about two ports at once: its outcomes as chains of `+` and `×`, when two exclude each other, and where tables have to be added |
| `Directions.lean` | why a port has at most three perpendicular directions, and when it has the third |
| `Reading.lean` | what plus and minus signs say about two answers, from one rule: a reading of `0` never occurs |
| `SquaredRule.lean` | the squared rule for a shared port from three stated assumptions, that they do not contradict each other, and that the last two are needed |
| `Never.lean` | why a reading of `0` never occurs, from a port that rules something out, and what is left open without that |
| `Same.lean` | the same relation has the same odds: one assumption in place of two for the squared rule |
| `Joining.lean` | why tables are joined by multiplying and adding: some value fits at one shared port, a loop returns after two rounds at the next |
| `Closing.lean` | why a loop that returns after two rounds reads `0`: what the values round a loop are called is not a fact |
| `Chains.lean` | graphs without loops are tables, and the squared rule from chains of triangles with plain values only; where a loop stops being a table |
| `TwoAnswers.lean` | why exactly one of the three outcomes occurs: two questions, each answered by a value or its opposite, on a graph without loops |
| `Polarizers.lean` | three polarizers in whole numbers, from the squared rule: why one more filter lets more through, and an entangled pair as the same path with a bend |
| `Filter.lean` | a filter as a step that can be undone: where the light's past goes, why it comes out realigned, and why odds in a row multiply |
| `Matches.lean` | readers of a filter's note: they are forced to agree, the answer is not forced, and the light comes back only if every reading is undone |
| `Undoing.lean` | the graph of `TwoAnswers.lean` leaves the far end as it was exactly when it is made of filter steps, which can be undone |
| `EitherOrder.lean` | why nothing done at the near end reaches the far end: which end is asked first is not a fact |
| `Histories.lean` | why the order of asking is not a fact: both orders build graphs that say the same, records stay, and odds belong to what a graph says |
| `Reach.lean` | a graph without loops never leaves the numbers put in, and one loop of two triangles over `0` and `1` gives `i` |
| `Probes.lean` | switching from one probe to another along a named walk, when all probes agree on odds, and which loops choose or forbid an opposite |
| `OnePort.lean` | which loops can be at one port together: almost none with real numbers, and turns about two axes with `i`, from `0` and `1` |
| `OneGraph.lean` | both loops in one graph: opposites agree everywhere, but no value fits, so one open loop and not two axes is what needs `i` |
| `LoopAsks.lean` | the loops that keep an opposite and fit a real value are the questions filters ask, with the same odds; the record is extra |
| `Record.lean` | a filter with an unused record is one `×`, which gives the squared rule; plain `+` cannot be asked; a record used twice is a loop |
| `Askable.lean` | a graph without loops can be asked exactly when it keeps the sum of squares; `a y + b z = v` when `a² + b² = 1`; how such graphs grow |
| `ClosedLoops.lean` | a closed loop with two open ports is one link from outside; which can be asked; what closing loses |
| `FourWays.lean` | two ports that are not connected join in each of four ways a quarter of the time; entanglement swapping for real numbers |
| `ClosingOdds.lean` | any two open ports answer by the squares, so a loop closes in each way by its share; a turn in it gives `cos²` |
| `TwoRoutes.lean` | two routes add, and can differ only by a sign; a sign between them turns always into never |
| `Decay.lean` | the simplest decay: records turn a swing into a decay, and a sign between two routes changes how fast it goes, where, or both |
| `LeftBehind.lean` | what a loop leaves when it closes: nothing or one of three kinds, with `−1` for one round another; never one alone in a ring without a turn |
| `TurnSize.lean` | what could set the size of a turn: a small one takes three constraints, and whole numbers put it on a ladder |
| `HiddenTurns.lean` | an open loop makes the number of a graph 0, and where a turn sits in a joined graph cannot be seen from outside |
| `Passing.lean` | a mark on both ports of a join is no record, and only the mirror passes a `×` node without leaving one |
| `OnlyMirror.lean` | light that takes a route without leaving a record marks ports with the mirror; what else can cross a finished graph |
| `ManyRoutes.lean` | when light crosses a growing graph makes no difference, and random signs weaken it by the number of routes |
| `RecordReuse.lean` | of the four kinds a turn leaves only the opposite alone; what gets through a circuit of it is one factor for each record, if none is met more than twice |
| `ReuseRule.lean` | a signal meets A, B, A, B: when A can be replaced by a fresh record, for tests of the signal alone and with a reference |
| `Retire.lean` | a program that says whether the last meeting with a record can use a fresh one |
| `RetireProof.lean` | that the program is right, for every circuit it reads |
| `RetireGates.lean` | the same program for complex gates, and for `CX` between any two wires |
| `RetireGatesProof.lean` | that it is right; with complex tests a reference adds nothing |
| `Links.lean` | when places can be found that meet every link; places up to what is not told apart; when steps can all have values, and the one reason they cannot |
| `Turns.lean` | full turns counted by signs, for any steps; the count belongs to the loop; labels that keep it |
| `Around.lean` | zeros of a polynomial inside a loop, counted by turning; when the count ends, and that it is right; boxes |
| `Finding.lean` | the search that puts every zero in a small box of its own; that it always ends, and misses none |
| `Debts.lean` | debts on links that can flip or multiply: what can settle, in fractions and in whole amounts; one loop and its value; what runs downhill and what circles |
| `DebtsNear.lean` | looking only at neighbours, over and over, closes in on the settled state |
| `DebtGraph.lean` | debts at closings of `+` and `*`; corners; a root as a debt that shrinks and never clears |
| `Openings.lean` | one pair opened with a given sum and product; all four recipes from `0` and `1`, and all sixty-four with a second pair |
| `Couplings.lean` | two pairs that need not commute; quaternions, fermions and `SL(2, ℤ)`; all thirty-two recipes |
| `Kinds.lean` | what two coupled pairs make, for any closings: the algebra, its size, when everything can be undone, and the three kinds over the real numbers |
| `Grids.lean` | every node opened into its neighbours: hexagons, waves, and crossed grids, which hold only bits |
| `Flip.lean` | swapping `+` and `*`: rings never survive it, logic does, and quarter turns become split numbers |
| `Choices.lean` | on a grid, choosing which opening is `+` once or at every node; anchors; strips |

## Building

`lake build Distinctions`.
