# Cryptids: hand-designed Turing machines for open conjectures

Small 2-symbol Turing machines, in the spirit of the [twin-prime beeper](../twin/), each tied to a
famous open problem. A machine's halting mode *is* the conjecture:

| mode | stops by | the machine ... | open problem is equivalent to |
|---|---|---|---|
| **BB** | a specified halt (`---`) | halts iff a counterexample is found | the machine never halts |
| **BBB** | beep / quasihalt | beeps once per "event" | it beeps only finitely often (quasihalts) |
| **BBBB** | beep + boop / pseudoquasihalt | outputs #beeps between boops | some value recurs forever (pseudoquasihalts) |

Each machine is hand-designed in the shared DSL (`tm.py`), checked beep/halt-for-event against a
Python reference by simulation, then SAT-minimised ("golfed") with `native/exact.py`.

## Harness (`tm.py`)

A machine is a dict `T[name] = (on0, on1)`; each entry is `(write, move, next)`, the reserved
`HALT` (a *specified* halt), or `None` (a *don't-care* — a transition the design proves is never
taken). `HALT` and `None` both export as `---`, but golfing preserves a specified halt (it is a real
outcome) while filling don't-cares freely; `to_exact`/`golf` route a specified halt through a
protected sink state so two states merge only if they halt on exactly the same inputs.

- `tm.run(T, start, steps, beep=, boop=, trace=)` — simulate from the blank tape.
- `tm.tables / tm.export` — the repo's `.txt` / `.tbl` / `.json` formats.
- `tm.golf(T, start, beep=, boop=)` — Moore reduction (`tm.reduce`), the best of several
  randomised greedy merges, then an exact SAT search bounded below the greedy result under a
  conflict budget. Halt sink, beep and boop are protected from every merge.

`python3 cryptids/test_harness.py` validates the harness against the committed twin machine
(exact export match; golf back to the minimal 19 states).

## Building blocks

- `gadgets.py` — verified unary gadgets (copy, divisibility, equality) on the 4-symbol alphabet
  `B M 0 1`; `primes.py` — a prime generator built from them (enters `PR` once per prime).
- `compile42.py` — 4-symbol logical machine → 2-symbol table (each logical cell is two physical
  cells), keeping specified halts (`halts=`) apart from don't-cares. `compile_sides` wraps the
  repo's side-aware compiler (`native/compile2.py`) and is the one used for the exports.

## Machines

| machine | mode | conjecture | logical states | 2-symbol states | files |
|---|---|---|---|---|---|
| perfect cuboid | BB | no perfect cuboid exists | 66 | 110 | `cuboid.py`, `test_cuboid.py`, `machines/perfectcuboid_native.*` |
| Gilbreath | BB | every difference row of the primes starts with 1 | 111 | 182 | `gilbreath.py`, `test_gilbreath.py`, `machines/gilbreath_native.*` |
| abc (flagship) | BBBB | the abc conjecture | 196 | 339 | `abcrad.py`, `test_abcrad.py`, `machines/abc_native.*` |
| Singmaster (full) | BBB | N(a), the multiplicity of a in Pascal's triangle, is bounded | 72 | 123 | `singmaster.py`, `test_singmaster.py`, `machines/singmaster_native.*` |
| Mersenne primes | BBB | infinitely many Mersenne primes | (direct 2-symbol) | 22 | `mersenne.py`, `test_mersenne.py`, `machines/mersenne_native.*` |
| Erdős–Moser | BB | 1^k + … + (m−1)^k = m^k only for 1 + 2 = 3 | 68 | 126 | `erdosmoser.py`, `test_erdosmoser.py`, `machines/erdosmoser_native.*` |
| 196 / Lychrel | BB | 196's reverse-and-add trajectory never reaches a palindrome | 87 | 141 | `lychrel.py`, `test_lychrel.py`, `machines/lychrel196_native.*` |
| Erdős–Straus | BB | every n ≥ 2 has 4/n = 1/x + 1/y + 1/z | 91 | 184 | `erdosstraus.py`, `test_erdosstraus.py`, `machines/erdosstraus_native.*` |
| Beal | BB | A^x + B^y = C^z, x, y, z ≥ 3 forces a common factor of A, B | 119 | 216 | `beal.py`, `test_beal.py`, `machines/beal_native.*` |
| Hadamard | BB | a Hadamard matrix of every order 4k exists | 100 | 167 | `hadamard.py`, `test_hadamard.py`, `machines/hadamard_native.*` |
| Graceful tree | BB | every tree has a graceful labeling | 250 | 372 | `graceful.py`, `test_graceful.py`, `machines/graceful_native.*` |

**Perfect cuboid** (`cuboid.py`). Halts iff some positive a, b, c make a²+b², a²+c², b²+c² and
a²+b²+c² all perfect squares. It walks every composition a+b+c = N (N = 3, 4, …), each step a
one-cell move of a wall, so no comparisons are needed. Squares are built as sums of odd numbers
and tested by subtracting odd numbers — no multiplication. One step counter on the tape drives the
fixed schedule `A B Q  A C Q  B C Q  A B C Q  HALT` (X = add x² to the scratch sum, Q = square
test). `test_cuboid.py` checks the per-triple test outcomes against a reference for all
compositions up to N = 12, plus two positive controls that halt after 1 or 2 passed tests and
stop exactly on the reference's first such triple ((3,4,1) and (4,3,3)); the first control is
also compiled and golfed to 2 symbols and still halts on (3,4,1). The committed table (154
compiled → 110 golfed) runs 2·10⁷ steps without halting.

**Gilbreath** (`gilbreath.py`). The prime generator of `primes.py`, mirrored so it grows leftwards
and its home wall stays put (started at m = 3), feeds a rolling anti-diagonal `L = [R_0[j], R_1[j-1], …, R_j[0]]` held far to its right: each new prime p
rebuilds it as `new_0 = p`, `new_{k+1} = |new_k − L_k|` (unary pairing of the first old block
against the last new block, leftover appended, old block erased), and the final entry
`R_{j+1}[0]` must be exactly 1, else HALT. The array drifts right as it is rebuilt and the
generator grows away from it, so the gap never closes. Tests: the array equals the reference diagonal at each of the first
30 checks (primes to 127), the gap never closes, and an `expect=2` control halts at the first
check both logically and after compile + golf.

**abc** (`abcrad.py`, BBBB). For every coprime a + b = c (all compositions of c = 2, 3, …,
coprimality by subtractive Euclid on copies) with r = rad(abc) < c, it outputs n₀ + 1 — that many
beeps, then a boop — where n₀ is the least n with cⁿ > rⁿ⁺¹. If abc fails, some n has infinitely
many triples with cⁿ > rⁿ⁺¹, all with n₀ ≤ n, so some value recurs forever (pseudoquasihalts); if
abc holds, a value m + 1 needs cᵐ > rᵐ⁺¹, which only finitely many triples satisfy. ("For each n,
finitely many triples with cⁿ > rⁿ⁺¹" is the standard equivalent of the ∀n ∃K form cⁿ ≤ K·rⁿ⁺¹.)
The radical needs no factor list: x = abc is reduced in place by `while d² | x: x := x/d`
(one pass divides by d while a second hole counts the quotient mod d) until d > x. The power
loop keeps `c r [gap] L R` with L = cⁿ, R = rⁿ⁺¹ and a single shared multiplier: the operand is
marked by one 0 cursor in c or r, and the product of it with the first block after the gap is
appended at the end while that block is erased, so the shape is preserved and the cursor's block
tells the two multiplications apart. Tests: the (a, b, c, rad) reaching the c > r check match the
reference for the first 22 coprime triples; the power loop beeps n₀ + 1 times from constructed
tapes; the oracle variant (cⁿ > rⁿ, `machine(oracle=True)`) outputs 1 exactly at (1, 8, 9) and
(8, 1, 9), logically and after compile + golf. The committed 339-state table was run in C to its
first two outputs: 6 at (1, 8, 9) (9⁵ > 6⁶) after 4.18·10¹⁰ steps, and 6 again at (8, 1, 9).
`abcconj.py` is an earlier stack-language program for the literal ∀n ∃K form (one counter Kₙ per
n on a FIFO queue); it is verified logically but compiles far larger (996 states), so it is
not exported.

**Mersenne primes** (`mersenne.py`, BBB). Designed directly in 2 symbols, like the
[twin-prime beeper](../twin/): the same `D 0 R` trial-division walk, a check for d | m only, and a
rebuild that doubles the block of m + 1 ones (erase the leftmost one, append two beyond a
separator) so the candidates are 3, 7, 15, 31, … = 2ⁿ − 1. 22 states; the test checks the beeps at
3, 7, 31, 127 and that the committed files are the design.

**Singmaster** (`singmaster.py`, BBB). It builds Pascal's triangle row by row in unary (each
entry of the last row is copied twice to the end, closing the open new entry in between, so
new_k = e_(k-1) + e_k) and keeps a record R at the left edge of the tape, where it can grow.
For a = 1, 2, … (a is read off the newest row as C(a, a−1)) every entry of rows 0..a is compared
with a; each match uses up a unit of R, and a match beyond R grows R by one and beeps. So the
beeps count the increases of the record max N(a): infinitely many iff N is unbounded. Tests: after
each a ≤ 12 the tape is exactly R = the running record plus rows 0..a, and the beeps come at
a = 1, 1, 10 (records 2, 3, 4; a = 1 adds a constant). Entries are exact, so row a has 2^a units:
the machine is correct but reaches a = 120 (the next record, N = 6) only in principle.

**Erdős–Moser** (`erdosmoser.py`, BB). For each m the tape holds the pairs (i, i^k), i = 1..m,
in unary; a multiply pass rebuilds the list beyond its end with p → b·p, and S = p_1 + … + p_(m−1)
is compared with P = p_m unit by unit. S/P = Σ (i/m)^k falls strictly in k, so k grows until
S ≤ P: equality halts, S < P resets the list to (i, i) for m + 1 (whose first multiply pass gives
k = 2, so 1 + 2 = 3 is never seen). Tests: the (m, k, S, P) sequence for m ≤ 7 decoded at every
compare, and a k = 1 oracle that halts at 1 + 2 = 3, logically and compiled + golfed.

**196 / Lychrel** (`lychrel.py`, BB). Decimal digits are unary blocks (d + 1 ones). The tape keeps x
twice, LSD first (S) and reversed (P), so x + rev(x) is a zip of P and S; each pair's units are
appended at the right end into a block that already holds the carry, a count back over 12 units
decides the next carry, and the finished digit is copied to the left end, so the next round
again finds its number and its reversal side by side. A palindrome check (P = S blockwise) runs
before each round. Tests: x = 196, 887, 1675, … (10 rounds) decoded at every compare;
controls 87 (4 rounds), 89 (24 rounds), 10, 19, 5, 1221 halt at the right palindromes.

**Erdős–Straus** (`erdosstraus.py`, BB). With a = 4x − n and b = nx the equation becomes
1/y + 1/z = a/b, so z = by/D with D = ay − b. For each n the machine tries x = n, n − 1, … while
a ≥ 1, and for each x it tries y = 1, 2, … while D ≤ b. D > 0 with D | by is a solution. The tape
holds D as signed unary at its left end (zeros negative, ones positive), then a, n², n, b and
by. Each y-step adds a to D one unit at a time and appends b to by. Divisibility is checked by
walking a mark through D once per unit of by. Each x-step takes 4 off a and n off b. If a runs
out, HALT. Tests: every divisibility test for n ≤ 14 is decoded and matches the reference, in
the reference's order. An x = n-only oracle halts at n = 7, both logically and after compiling
and golfing.

**Beal** (`beal.py`, BB). The machine runs N = 2, 3, … in unary. If N is a perfect power with
exponent ≥ 3, it tries every smaller such power P with Q = N − P. If Q is also such a power and
gcd(P, Q) = 1, it HALTs. A or B = 1 can be skipped because, by Mihăilescu, 1 + B^y = C^z has no
solution with y, z ≥ 3. The perfect-power test takes c = 2, 3, … and multiplies p = c^k up to
the target in unary, so N is a power iff some c^k equals it. It stops once c³ exceeds the
target. The powers found so far form a growing list on the tape. Subtractive Euclid works in
place: the larger number loses the prefix that matched the smaller, until both run out
together, and the gcd is 1 iff exactly one unit remains. Tests:
- every power test up to N = 130 is decoded: the list holds exactly the powers below N, and the
  (N, P) pairs come in the reference's order;
- the gcd routine alone is right for all pairs up to 24;
- an oracle without the gcd test halts at 8 + 8 = 16, both logically and after compiling and
  golfing.

**Hadamard** (`hadamard.py`, BB). For n = 4, 8, … every ±1 matrix is tried, counting through
them as an n²-bit number. Each row is M, a flag, then n (entry, mark) pairs. The two flagged
rows are compared column by column, adding ±1 to a signed tally at the left end, and they are
orthogonal iff the tally comes back empty. The flags step through every pair (i, j). If all
pairs pass, n += 4 is written over the matrix and a fresh one is built. If the counter carries
out, there is no Hadamard matrix of that order: HALT. Tests:
- every candidate is decoded: 0, 1, … for n = 4 up to the first Hadamard matrix (854), then
  500 more for n = 8;
- started at the odd order 3, it halts after all 2⁹ candidates, both logically and after
  compiling and golfing.

**Graceful tree** (`graceful.py`, BB). For n = 2, 3, … the machine runs through every tree on
n vertices as a parent array p_i = i − r_i (1 ≤ r_i ≤ i). For each tree it tries every labeling
in {0..n−1}^n. Each vertex is a row of 5-cell groups holding thermometer codes:
- v, the label;
- d, the edge difference;
- e, the row's own index i;
- r, the parent offset;
- m, a mark.

Thermometer column counts determine a multiset. So a column sweep that adds x − e to a signed
tally, column by column, checks that the labels are a permutation (x = v) and then that the
differences are too (x = d, with d_0 = 0). To compute d_i, a cursor flag walks up r_i rows to
the parent, and the two rows are compared column by column: the Hamming distance of two
thermometer codes is the difference of their values. A graceful labeling moves on to the next
tree. If the labelings run out, the machine HALTs. If the trees run out, it rebuilds the rows
for n + 1. Tests:
- every accepted (tree, labeling) for n ≤ 5 matches the reference: every tree in order, each
  with its first graceful labeling, and every e and d field checks out;
- an oracle that rejects every labeling halts on the first tree, both logically and after
  compiling and golfing.

`ustack.py` (+ `test_ustack.py`) compiles a small unary stack language (named slots, a FIFO queue,
beep/boop) to logical machines; it is the quick route for arithmetic programs, at a large size cost.

All of the BB, BBB and BBBB cryptids listed above are done.

**Beep transitions.** Every beeper here also has a version with the beep on one instruction
instead of a state. Mersenne (21), twin primes (18), Singmaster (122) and abc (337) are smaller by
a state merge. Mira-Cult's 17-state Collatz beeper is now Lean-proved. See
[beep-transitions.md](beep-transitions.md), which also covers the other beep-state entries on
the wiki's Cryptids page.
