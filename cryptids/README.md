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
- `tm.golf(T, start, beep=)` — exact-minimise, returning a renamed machine dict.

`python3 cryptids/test_harness.py` validates the harness against the committed twin machine
(exact export match; golf back to the minimal 19 states).

## Machines

_in progress_ — Gilbreath first, then perfect cuboid, then the abc flagship (BBBB).
