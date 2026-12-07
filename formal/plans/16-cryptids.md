# 16 — Cryptids (`cryptids/`): one theorem per machine

Eleven hand-designed machines for open problems (`cryptids/README.md`). Each gets a
comparator-checked theorem in its own Challenge, `ChallengeCryptids.lean` (the main
`Challenge.lean` is at its 100 KiB cap):

| machine | mode | statement |
|---|---|---|
| Mersenne primes | BBB | `ZC.Quasihalts ZC.mersenneMachine ↔ ¬ ZC.MersennePrimes` |
| Singmaster (full) | BBB | `ZC.Quasihalts ZC.singmasterMachine ↔ ZC.Singmaster` (N bounded) |
| perfect cuboid, Gilbreath, Erdős–Moser, 196, Erdős–Straus, Beal, Hadamard, graceful tree | BB | `ZC.Halts ZC.xMachine ↔ ¬ ZC.X` |
| abc | BBBB | `ZC.Pseudoquasihalts ZC.abcMachine ZC.abcBoop ↔ ¬ ZC.ABC` |

## Layout (done)

- **Trusted:** `ZP/Cryptid/Defs.lean` (namespace `ZC`): verbatim copies of `TM`, `Conf`, `TM.step`,
  `TM.conf`, `Quasihalts`, plus `Halts` and `IsPrime`. One `ZP/Cryptid/Defs<X>.lean` per conjecture and
  the generated `ZP/Cryptid/Table<X>.lean` (`gen_table.py` `CTABLES`; a BB machine has no beep, so
  its `beep` field is the table length). The definitions live in their own namespace because the
  cryptid Challenge must be self-contained: the project module `ZP/Cryptid/AllDefs.lean` is the same
  generated block (`gen_challenge.py`, `CROOTS`), and it can sit beside `ZP/AllDefs.lean` in one
  environment only under another namespace.
- **Bridge** (`ZP/Cryptid/Bridge.lean`): `ZC.TM.toZP`, `conf_toZP`, `halts_iff`, `quasihalts_iff`, so
  the whole `ZP` development applies.
- **Direct tables** (`ZP/BinRun.lean`): the twin proof's stream-zipper lemmas with the machine as a
  parameter, and `quasihalts_of_segs` (a sequence of segments, each beeping once iff `bad n`, gives
  `Quasihalts M ↔ ∃ N, ∀ n ≥ N, ¬ bad n`).
- **Compiled halting** (`ZP/CompileHalt.lean`): `Cert.halts_iff`. If the logical machine runs forever
  exactly when `P` holds and otherwise reaches one of the listed specified halts `H`, and the kernel
  checks (`checkHalt`) that the table, entered as each listed gadget, halts within its window, then
  `Halts K.T ↔ ¬ P`.

## Per machine

1. **Mersenne** (`ZP/Cryptid/Mersenne.lean`), done: the twin walk renumbered, a `d ∣ m`-only
   check, the doubling rebuild (`dblStep`, `dbl`, `rb`), candidates `2 ^ (n + 2) - 1`.
2. **BB machines**, each in two parts:
   - *certificate*: (a gadget may read the neighbouring cells: `checkOne` runs it in the 6-cell
     window under all 16 neighbour contents, and `gen_cryptid.py` simulates the same; exact golfs
     produce such gadgets) `gen_cryptid.py NAME` (written; tried on 196, whose entry map it recovers)
     writes `ZP/Cryptid/Logic<X>.lean`: the `LTM` table, `entry`/`side`/`glen`, the halt list `H`,
     `Cert.OK` and the `checkHalt` facts by `decide +kernel`, and `x_halts_iff` (the table halts iff `¬ P`
     given the two logical facts). It needs `ZC.xMachine`: add the table to `gen_table.py`'s `CTABLES`
     and `gen_challenge.py`'s `CROOTS`. Do this only after the
     golfed tables are final (`cryptids/golfsearch.py`), since the certificate is for one table.
   - *logical correctness*: `P → ∀ k, ∃ c, L.conf k = some c` and `¬ P → reaches H`, with
     `ZP/SymExec.lean` segments for each phase and loop inductions over the unary tape layout that
     `cryptids/test_<x>.py` already decodes. **196 is done** (`ZP/Cryptid/Lychrel.lean`, 841 lines, on
     38 generated segments in `ZP/Cryptid/LychrelSeg.lean` from `scripts/gen_lychrel.py`: a compare pass,
     an add pass digit by digit, a copy, the round end; `lnorm` keeps every junction in one normal form).
     **Perfect cuboid is done** (`ZP/Cryptid/Cuboid.lean`, 513 lines, on 36 segments from
     `scripts/gen_cuboid.py`). The generators share `scripts/segkit.py`, the Lean side
     `ZP/Cryptid/SegBase.lean`. **Erdős–Moser is done** (`ZP/Cryptid/ErdosMoser.lean` on 33 segments
     from `scripts/gen_erdosmoser.py`: a multiply pass, a mark-and-search compare, unmarking walks, a
     reset pass; `S / P` decreases strictly in `k`, and Bernoulli gives `S ≤ P` at `k = (m - 1)² + 2`).
     **Erdős–Straus is done** (`ZP/Cryptid/ErdosStraus.lean` on 43 segments from
     `scripts/gen_erdosstraus.py`: for each `n` the search over `x = n, n - 1, …` and `y = 1, 2, …`
     keeps `D = a y - b` signed in unary and tests `D ∣ b y` by a counter that cycles mod `D`; sorting
     `x ≤ y ≤ z` puts every solution in the search, and `grind` does the ring identities).
     **Hadamard is done** (`ZP/Cryptid/Hadamard.lean` on the segments from `scripts/gen_hadamard.py`:
     the candidate test is a double loop over row pairs with a signed unary tally, failure clears the
     marks and increments the matrix as one binary counter; `val`/`cur` enumerate every candidate in
     order, so the first orthogonal one is reached, or the counter overflows and the machine halts).
     **Beal is done** (`ZP/Cryptid/Beal.lean` on the segments from `scripts/gen_beal.py`: `is_power`
     by unary multiply-and-compare over the bases `c` while `c^3 ≤ w`, the pairs `(P, N - P)` over
     the stored powers, and the in-place subtractive Euclid whose gaps grow as runs of `M`; the
     statement takes `A, B ≥ 2`, the case `A = 1` being Mihăilescu's theorem).
     **The graceful tree is done** (`ZP/Cryptid/Graceful.lean` on the segments from
     `scripts/gen_graceful.py`: rows of thermometer-coded groups, a column sweep on a signed tally
     checks that the labels and then the computed differences are permutations of `0, …, n - 1`;
     two odometers, labelings inside trees, are enumerated in order through a mixed-radix value
     `oval`, so the first graceful labeling is reached, or the labelings run out and it halts).
     **Gilbreath is done** (`ZP/Cryptid/Gilbreath.lean` on the segments from `scripts/gen_gilbreath.py`:
     the prime generator is mirrored so it grows away from the array; per prime the array, the last
     column of the difference rows, is rebuilt one `|A - B|` at a time, and `gilbreath_iff` reduces
     the conjecture to the last entry being `1` for every prime `p ≥ 3`).
     196 took about 1300 lines in all.
3. **Singmaster** (BBB, compiled) **is done** (`ZP/Cryptid/Singmaster.lean` on the segments from
   `scripts/gen_singmaster.py`): one round per value `a + 1` builds row `a + 1` and compares every
   token with a copy of `a + 1`; a round can beep several times, so its runs are `BR` (steps
   through the beep state, beeping iff) and `macroSim_of_BR` gives the `LMacroSimB`. The record
   ends at `max R (cnt (a + 1))`, and `bound_iff`/`quasi_iff` turn "finitely many beeping rounds"
   into a bound on the multiplicities.
4. **abc** (BBBB) **is done** (`ZP/Cryptid/ABC.lean`): `ABCRun.lean` runs one round per composition
   `pp n` (`round`, on the segments from `scripts/gen_abc.py`), a round booping at most once with the
   output `Out`; `rounds_recur` (`Boop.lean`) turns the rounds into "some output recurs forever",
   `abc_iff` (`ABCMath.lean`) shows that is `¬ ABC`, and two certificates (beep and boop, the same
   gadgets) carry both events to the table at the same host times (`Cert.event`, `recur_iff`).

## Checklist

- [x] namespace `ZC`, `ChallengeCryptids.lean`, `SolutionCryptids.lean`, `comparator_cryptids.json`
- [x] `Bridge`, `BinRun`, `CompileHalt`
- [x] Mersenne
- [ ] certificates for the eight BB tables (after the golf audit)
- [x] 196 (certificate and logic)
- [x] perfect cuboid
- [x] Erdős–Moser
- [x] Erdős–Straus
- [x] Hadamard
- [x] Beal
- [x] graceful tree
- [x] Gilbreath
- [x] Singmaster
- [x] abc
