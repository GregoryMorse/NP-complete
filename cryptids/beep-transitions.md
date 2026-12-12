# Beep transitions

The Beeping Busy Beaver community is standardizing on beep *transitions* (instructions): a machine
beeps each time it runs one marked instruction, state `q` reading `b`, and it quasihalts iff it runs
that instruction only finitely often. The machines in this repository were designed with a beep
*state* (quasihalting means the beep state is visited only finitely often). The beep-state versions
stay as they were; this page adds a beep-transition version of each of them, and of the other
beep-state entries on the wiki's [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids#Beeping_Busy_Beaver)
page.

States are numbered from 0 in the order of the table file, or named `A`, `B`, … in the standard text.

## Moving the beep without changing the machine

Three facts about a table turn a beep state into a beep transition. None of them needs to know what
the machine computes; each is a decidable check on the table (`formal/ZP/BeepTr.lean`).

1. **The beep state's other instruction halts.** If the beep state `p` has only one defined
   instruction `(p, b)`, the machine is in `p` reading `b` at the same times it is in `p`, except
   possibly once, just before it halts. So the same table with `(p, b)` marked quasihalts iff the
   beep-state machine does (`ZP.quasihaltsAt_of_halt`).
2. **One instruction enters the beep state.** If `(q, b)` is the only instruction that moves to
   `p`, it runs exactly one step before each visit to `p` (`ZP.quasihaltsAt_of_entry`).
3. **Merging states.** With the beep on an instruction, the beep state no longer needs to stay
   apart from the other states. If a smaller table agrees with a renamed copy of the original on
   every defined instruction, and the original never halts, the two run in lockstep. The marked
   instruction then runs at the same times in both, provided that no other merged state defines
   it (`ZP.quasihaltsAt_refine`). `cryptids/beeptr.py` finds the merges, builds the tables
   (`machines/<name>_tr_native.*`) and checks them by simulation.

## The machines

| machine | beep state (states, beep) | beep transition (states, marked instruction) | how | Lean |
|---|---|---|---|---|
| P = NP via SUBSET-SUM (`zp`) | 278, state 10 | 278, 10 reading 1 | 1 | `ZP.beep_transitions` |
| P = PP (`zpp`) | 295, state 15 | 295, 15 reading 1 | 1 | `ZP.beep_transitions` |
| P = PSPACE (`zps`) | 291, state 10 | 291, 10 reading 1 | 1 | `ZP.beep_transitions` |
| factoring (`zfactor`) | 324, state 5 | 324, 5 reading 1 | 1 | `ZP.beep_transitions` |
| discrete log (`zdlog`) | 400, state 4 | 400, 4 reading 1 | 1 | `ZP.beep_transitions` |
| graph isomorphism (`zgi`) | 415, state 4 | 415, 4 reading 1 | 1 | `ZP.beep_transitions` |
| NTT multiplication (`zntt`) | 469, state 12 | 469, 441 reading 0 | 2 | `ZP.beep_transitions` |
| matrix multiplication ω = 2 (`zmul`) | 403, state 30 | 403, 30 reading 0 | 1 | `ZP.beep_transitions` |
| NP = coNP (`zconp`) | 317, state 7 | 317, 7 reading 0 | 1 | `ZP.beep_transitions` |
| P = BPP (`zbpp`) | 333, state 15 | 333, 15 reading 1 | 1 | `ZP.beep_transitions` |
| polynomial identity (`zppoly`) | 325, state 6 | 325, 308 reading 0 | 2 | `ZP.beep_transitions` |
| P = NC / linear programming (`zlp`) | 373, state 6 | 373, 6 reading 1 | 1 | `ZP.beep_transitions` |
| L = NL (`zlnl`) | 415, state 6 | 415, 6 reading 1 | 1 | `ZP.beep_transitions` |
| matrix multiplication (`zmm`) | 494, state 30 | 494, 30 reading 0 | 1 | `ZP.beep_transitions` |
| twin primes | 19, state 5 (F) | 19, F reading 0; **18**, E reading 0 | 1; 2 + 3 | `ZP.beep_transitions`; `ZC.twin_tr_quasihalts_iff` |
| Mersenne primes | 22, state 10 | **21**, 9 reading 0 | 2 + 3 | `ZC.mersenne_tr_quasihalts_iff` |
| Singmaster | 123, state 7 | **122**, 121 reading 0 | 2 + 3 | `ZC.singmaster_tr_quasihalts_iff` |
| abc (BBBB) | 339, beep 2, boop 3 | **337**, beep 288 reading 1, boop 286 reading 0 | 2 + 3 | `ZC.abc_tr_pseudoquasihalts_iff` |
| Collatz (Mira-Cult) | 17, state O | 17, N reading 0 | 2 | `ZC.collatz_quasihalts_iff`, `ZC.collatz_tr_quasihalts_iff` |

Bold counts are smaller than the beep-state tables:
- **twin primes**: state 5 merges into state 3;
- **Mersenne**: state 10 merges into 8;
- **Singmaster**: 7 merges into 39;
- **abc**: the beep state 2 merges into 158 and the boop state 3 into 337.

For abc, both the beep and the boop move to an instruction, which is BBBB in Bram Cohen's
instruction form (`ZC.PseudoquasihaltsAt`).

The other merges `beeptr.py` looked for:
- none exist for the other twelve complexity machines, for Collatz or for Fermat;
- `zppoly` admits one (state 84 into 6, 325 → 324), but the main Challenge has no room for
  another table, so it is not certified.

Every Lean theorem above uses only `propext`, `Classical.choice` and `Quot.sound`, and is checked
by the comparators:
- `ZP.beep_transitions` is in the main Challenge (`formal/Challenge.lean`);
- the `ZC.*` theorems are in the cryptid Challenge (`formal/ChallengeCryptids.lean`).

**Collatz.** The 17-state beeper is Mira-Cult's (`Mira-Cult/math`, `turing-machines/collatz/beeping17`).
Its README gives an ordinary proof and notes the machine is not Lean-certified.
`formal/ZP/Cryptid/Collatz.lean` now proves it: the machine beeps infinitely often iff every positive
integer reaches 1 under the Collatz map. The proof cuts the run into segments:
- a halving step;
- an odd step;
- one segment per visit to O while the counter is copied.

O is entered only by N reading 0, so with that instruction marked, the same table is the
beep-transition machine.

## The other entries on the wiki page

- **Fermat primes, BBB(16)** (Charlie Reams). The wiki lists it with *beep state P*, but its README
  and its Lean theorem (`TM.FermatPrimesInf.M16`) put the beep on the *transition* P reading 0. As a
  beep-state machine it would beep at every P reading 1 too: P is visited 671 times in the first
  2·10⁷ steps, 667 of them reading 1. So it is already a beep-transition machine; only the wiki's
  label needs fixing: "beep transition: P reading 0". Its Lean proof builds independently: with
  Lean 4.15, `TM.FermatPrimesInf.M16.quasihalts_iff` uses only `propext`, `Classical.choice` and
  `Quot.sound`, and its table `delta2` is the wiki's string row by row (P is `G0`). So the
  "Not independently verified" note can go.
- **Twin primes, BBB(18)** (Charlie Reams), **Weak Erdős ternary** (BBB(4,4)), and Mira-Cult's
  **P = NP** (285) and **NP = coNP** (284, 266) machines already have beep transitions.
- **Mother of Giants**, BBB(5). These are machines found "in the wild" that probviously quasihalt by
  spinning out: eventually they run one instruction forever. Every other instruction (and every
  other state) then runs only finitely often, so they quasihalt in both senses. There is no table
  to convert.

## Wiki rows

Beep-transition versions to add to the table. The beep-state rows stay, labelled
"(beep state)". In the template, `non_halt` is the wiki's parameter for "no halting transition".

```
| P = NP via SUBSET-SUM … (as before)
| [[Beeping Busy Beaver|BBB(278)]] (beep transition 10 reading 1; beep state 10)
…
| [[wikipedia:Twin prime#Twin_prime_conjecture|Twin prime conjecture]]
| Quasihalts iff the twin prime conjecture is false.
| [[Beeping Busy Beaver|BBB(18)]] (beep transition: E reading 0); [[Beeping Busy Beaver|BBB(19)]] (beep state F)
| [https://github.com/GregoryMorse/NP-complete/blob/main/machines/twinprime_tr_native.txt Machine code]
| [https://github.com/GregoryMorse/NP-complete/blob/main/formal/ZP/Cryptid/BeepTr.lean Lean proof]
|-
| [[wikipedia:Mersenne prime|Mersenne primes]]
| Quasihalts iff there are only finitely many Mersenne primes.
| [[Beeping Busy Beaver|BBB(21)]] (beep transition: J reading 0); [[Beeping Busy Beaver|BBB(22)]] (beep state 10)
| [https://github.com/GregoryMorse/NP-complete/blob/main/machines/mersenne_tr_native.txt Machine code]
| [https://github.com/GregoryMorse/NP-complete/blob/main/formal/ZP/Cryptid/BeepTr.lean Lean proof]
|-
| [[wikipedia:Singmaster's conjecture|Singmaster]]
| … (as before)
| [[Beeping Busy Beaver|BBB(122)]] (beep transition: 121 reading 0); [[Beeping Busy Beaver|BBB(123)]] (beep state 7)
| [https://github.com/GregoryMorse/NP-complete/blob/main/machines/singmaster_tr_native.txt Machine code]
|-
| Collatz
| Quasihalts iff the Collatz conjecture is false.
| [[Beeping Busy Beaver|BBB(17)]] (beep transition: N reading 0; beep state O)
| … | [https://github.com/GregoryMorse/NP-complete/blob/main/formal/ZP/Cryptid/Collatz.lean Lean proof] (Gregory Morse, Claude)
|-
| Fermat primes
| … | [[Beeping Busy Beaver|BBB(16)]] (beep transition: P reading 0)   ← relabel; it is not a beep-state machine
```

Beeping Booping Busy Beaver:

```
| [[wikipedia:Abc conjecture|abc conjecture]]
| Pseudoquasihalts iff the abc conjecture is false.
| [[Beeping Busy Beaver#Beeping Booping Busy Beavers|BBBB(337)]] (beep transition 288 reading 1, boop transition 286 reading 0); BBBB(339) (beep state 2, boop state 3)
| [https://github.com/GregoryMorse/NP-complete/blob/main/machines/abc_tr_native.txt Machine code]
| [https://github.com/GregoryMorse/NP-complete/blob/main/formal/ZP/Cryptid/BeepTr.lean Lean proof]
```
