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
| perfect cuboid | BB | no perfect cuboid exists | 66 | 111 | `cuboid.py`, `test_cuboid.py`, `machines/perfectcuboid_native.*` |
| Gilbreath | BB | every difference row of the primes starts with 1 | 114 | 194 | `gilbreath.py`, `test_gilbreath.py`, `machines/gilbreath_native.*` |

**Perfect cuboid** (`cuboid.py`). Halts iff some positive a, b, c make a²+b², a²+c², b²+c² and
a²+b²+c² all perfect squares. It walks every composition a+b+c = N (N = 3, 4, …), each step a
one-cell move of a wall, so no comparisons are needed. Squares are built as sums of odd numbers
and tested by subtracting odd numbers — no multiplication. One step counter on the tape drives the
fixed schedule `A B Q  A C Q  B C Q  A B C Q  HALT` (X = add x² to the scratch sum, Q = square
test). `test_cuboid.py` checks the per-triple test outcomes against a reference for all
compositions up to N = 12, plus two positive controls that halt after 1 or 2 passed tests and
stop exactly on the reference's first such triple ((3,4,1) and (4,3,3)); the first control is
also compiled and golfed to 2 symbols and still halts on (3,4,1). The committed table (154
compiled → 111 golfed) runs 2·10⁷ steps without halting.

**Gilbreath** (`gilbreath.py`). The prime generator of `primes.py` (started at m = 3) feeds a
rolling anti-diagonal `L = [R_0[j], R_1[j-1], …, R_j[0]]` held far to its right: each new prime p
rebuilds it as `new_0 = p`, `new_{k+1} = |new_k − L_k|` (unary pairing of the first old block
against the last new block, leftover appended, old block erased), and the final entry
`R_{j+1}[0]` must be exactly 1, else HALT. The array drifts right as it is rebuilt, so the
generator never reaches it. Tests: the array equals the reference diagonal at each of the first
30 checks (primes to 127), the gap never closes, and an `expect=2` control halts at the first
check both logically and after compile + golf.

Next: the abc flagship (BBBB), then the remaining BB/BBB cryptids.
