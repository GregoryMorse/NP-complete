# Atlas 2.0 binary Hall proofs and evaluation

The [retired binary pigeonhole input](https://benchmark-database.de/file/fa5c6d6736a42650656c5bc018413254)
uses **direct exclusions**. Its 23 five-bit rows encode 22 slots. The 115
variables occur in 230 width-five bans and 5,566 width-ten exclusions.
All seven [earlier arms](../atlas13/RESULTS.md) timed out at 300 seconds.
The RR156 frontend alone returned UNKNOWN. The new frontend proved UNSAT
in **12.07 ms** and independent LRAT replay took **41.25 ms**. These are
separate medians of three Linux runs with byte-identical proofs.

The [separate pilot](panel/RESULTS.md) found **zero extra solves** at a
fixed backend. The two tests answer different questions. The first
measures the cost of a known opportunity. The second asks how often a
new opportunity appeared in a fixed sample.

## Certificate

[Recognition](../../native_sat/binary_hall.cpp) groups bits by their
incidence in pair constraints. The first row supplies slot names. Pair
maps must align every legal value of each participating row bijectively
with those names. Each additional pair must agree on every slot.
Variable IDs, clause order and literal signs need no semantic labels.
With only two rows there is a single incidence class, so the recognizer
tries a contiguous split by variable ID and verifies it as usual.

For direct clauses the forbidden point pair supplies the map. For a
disjunction of signed difference witnesses, each witness must imply a
disagreement between two signed data bits. Two ternaries suffice. The
reverse implications in a full XOR definition are optional. These two
formats are recognized separately. All necessary pairs are checked
before proof output begins.

For each of the selected `k+1` rows the decoder builds a binary tree
in local bit order. A clause banning the current partial pattern cuts
off the branch before allocation. The retained root represents truth.
Each surviving child is equivalent to its parent conjoined with the
chosen bit. At depth one this is an equivalence with the bit alone.
The compiler emits the forward implications first, then the reverse
clause by RAT on the fresh wire.

A bottom-up RUP cover states that an active prefix reaches some legal
leaf. Under the negated cover, the child covers and reverse clauses
exclude both bit values. A pruned child uses the original ban and the
parent's path instead. The root cover is the row disjunction.

For each row pair and slot, assume both aligned leaf wires. Their
cached implication paths fix both data words. One direct clause then
conflicts, or one ternary per bit forces every difference witness
false and contradicts their disjunction. Both derivations cost **one
RUP addition per excluded pair** with different hint lengths.

The [certified choice view](../../native_sat/stream.hpp) supplies cell
literals, `row_alo(i)` and `slot_mutex(i,r,j)` to the [dense Hall
compiler](../../native_sat/dense_hall.cpp). The IDs may refer to input
clauses or derived clauses. A divergent bit also gives within-row
exclusion. The Hall proof needs no within-row clauses, so the adapter
does not materialize them. The sparse RR156 compiler remains separate.

### Exact size and bounds

Let `C` count retained first-level nodes, `D` retained deeper nodes and
`I` retained internal nodes including roots, summed over selected rows.

| Stage | Additions | Fresh variables |
|---|---:|---:|
| Prefix definitions and covers | `B = 2C + 3D + I` | `C + D` |
| Slot exclusions | `k²(k+1)/2` | 0 |
| RR145 contraction | `(11k³ - 6k² - 2k)/3` | `(2k³ - 2k)/3` |
| Total | `B + (25k³ - 9k² - 4k)/6` | `C + D + (2k³ - 2k)/3` |

For the public case the terms are 4,255 + 5,566 + 38,060 = **47,881**
additions and **8,280** fresh variables. The [Lean development](../../formal/NPFormal/BinaryHall.lean)
proves coverage, the two exclusion rules, within-row exclusion, the
Hall contradiction and the addition identity under their stated
premises. It checks the 22- and 64-slot arithmetic by evaluation.
The recognizer, hint ordering and serialized proof remain outside the
formalization. The checker replays the emitted file on the original CNF.

The bounded pass searches for a rectangle with equal domain sizes,
using the first `k+1` recovered rows. It accepts up to 16 bits, 64
legal slots and 128 rows, subject to shape, scan and proof budgets.
The input screen limits formulas to 50,000 variables and 250,000
clauses. Direct clauses require width `2b` with all other bans of width
at most `b`. Witness detection requires at least two bits and limits
the ternary index and per-witness search. These are detection limits.
A miss allows the remaining passes and backend to proceed.

At 64 slots, exclusions and contraction alone cost 1,086,080 additions.
The full six-bit decoder adds 28,535. The preflight limit is **1,150,000**
additions. In the eight-bit test, two prefix bans per row keep the
proof inside the cap. Listing all 192 forbidden values separately
requires 1,164,535 additions under this decoder. The pass declines
that input before writing any proof.

### Retired case and constructed controls

[Raw trials](binaryhall.json) include proof hashes and timings. The
[driver](binaryhall.py) gives the frontend ten seconds and checking
sixty seconds. Each synthetic control ran once. Times include process
startup. Larger proofs exceed the production controller's default
100 ms frontend budget.

| Input | Additions | LRAT bytes | Solve ms | Replay ms |
|---|---:|---:|---:|---:|
| Public 5-bit direct, 22 slots | 47,881 | 2,386,263 | 12.07 | 41.25 |
| 5-bit difference, 22 slots | 47,881 | 2,530,965 | 9.56 | 40.33 |
| 6-bit direct, 64 slots | 1,114,615 | 75,095,691 | 305.39 | 1,014.49 |
| 6-bit difference, 64 slots | 1,114,615 | 76,632,948 | 178.11 | 975.42 |
| 8-bit difference with prefix bans, 64 slots | 1,115,200 | 84,795,911 | 184.42 | 1,035.75 |
| 8-bit difference with individual bans, 64 slots | 0 | 0 | 44.55 | UNKNOWN |

## Pilot on nine additional family labels

The [selector](panel/select_cases.py) used only metadata from the seven
[GBD Main snapshots](panel/selection.json). It excluded any GBD ID,
isohash or family label in the 2023 through 2026 Main snapshots and
omitted the unclassified label `ssp-0`. It chose up to two cases per
retained 2020 through 2022 family, in hash order with opposite answers
preferred. There are six SAT and eleven UNSAT cases. This is a label
holdout relative to those snapshots. Overlap in mathematical structure
or earlier work elsewhere remains possible.

The [plan](panel/freeze.json) pinned the selection, code and executables
before fetching CNFs. The [input lock](panel/inputs.json) pins the
downloaded files. Each input ran on one core with the six arms ordered
by a hash of input ID and arm. Each arm ran once at seed zero with a
60 s solve cutoff including a 1 s frontend allowance, separate 180 s
checking cutoff, 6 GB decimal cgroup and no swap. A miss hands the
original file to one uninterrupted backend. Symmetry rewriting and
live search were disabled.

| Arm | Frontend | Backend | Backend proof mode |
|---|---|---|---|
| 13 | frozen 1.3 | CaDiCaL 3.1.0 | binary with advice |
| 156 | RR156 baseline | CaDiCaL 3.1.0 | binary with advice |
| 20 | full 2.0 | CaDiCaL 3.1.0 | binary with advice |
| 20-binary | full 2.0 | CaDiCaL 3.1.0 | binary |
| 20-text | full 2.0 | CaDiCaL 3.1.0 | text |
| 20-kissat | full 2.0 | Kissat 4.0.4 | binary with advice |

The [102 trials](panel/measurements.json) yielded 23 checked models, 20
verified refutations and 59 solver timeouts. There were no checker
failures. The [paired scores](panel/RESULTS.md) exclude checking time
from PAR-2. Key findings follow.

* All CaDiCaL arms solved the same seven inputs. The sole frontend hit
  was perfect-matching `116bae11`. RR156 cut its proof from 964,765 to
  284,117 bytes against an existing 1.3 solution. Binary Hall did not
  fire on this panel.
* Peak cgroup charge for 2.0 with CaDiCaL was 0.851 GB with text,
  0.421 GB with binary alone and 0.391 GB with binary plus advice.
  The latter two measurements differ by only 30 MB. This sample
  cannot establish a general memory saving from advice alone.
* Kissat added two refutations and lost one SAT case relative to
  CaDiCaL. Its eight verified solves cost 142.96 s of checking across
  the panel, against 3.64 s for CaDiCaL's seven. The two extra
  refutations and different proof formats both affect that comparison.

The [production adapter](../../native_sat/proof_io.py) keeps structural
LRAT in text. It decodes CaDiCaL binary LRAT into disposable text for
`lrat-check`, charging decoding to the checking budget. Binary DRAT
uses `drat-trim -i`. On supported systems the controller flushes and
advises only newly completed 64 MiB blocks of its own proof. Advice
is best effort and its absence does not prevent verification.

## Reproduction

From the repository root, audit the records without fetching any CNFs.

```sh
python -B -m unittest np.benchmarks.atlas20.test_binaryhall
python -B -m np.benchmarks.atlas20.panel.report
```

For native replay, use the [build instructions](../../native_sat/README.md)
and rebuild both tools and backends on Windows. The historical blind25
builder stays pinned. The current backend builder opens proof files in
binary mode on Windows. The checker also opens binary inputs in binary
mode, preserving embedded line-feed and Ctrl-Z bytes.

```sh
python -B -m np.native_sat.build --fetch
python -B -m np.native_sat.build --frontend-only
python -B -m np.native_sat.build_backends --fetch
python -B -m unittest np.tests.test_native_binary_hall np.tests.test_native_proof_io
python -B -m np.native_sat.route input.cnf --backend none --front-ms 1000 --proof-prefix answer
cd np/formal
lake build NPFormal.BinaryHall
```

For the public replay, decompress the file linked above to `input.cnf`
and check the input SHA-256 against [binaryhall.json](binaryhall.json).
The controller writes `answer.lrat` only after successful replay.

For a new Linux replication use a clean scratch checkout, GCC 11.5,
Python 3.12.7 and the compiler wrappers and timestamp in
[build_long.sh](../atlas13/build_long.sh). Use its `build_front`
function on the 1.3 sources from `567bce8` under `old/np/native_sat`
to create `old/bin/atlas-front`. Build the frontend from `b14da4b`
with `--frontend-only` and preserve it as `rr156/atlas-front`. Then
build current dependencies, backends and frontend. The runner checks
the historical executables against the earlier freezes.

The retired driver expects the public file at
`np/tmp/blind25/inputs/<gbd>.cnf`. The panel runner needs user systemd
scopes, cgroup v2, CPU IDs 32 through 48 and sufficient free resources
for 17 parallel cases under half host memory. Use the existing
selection for a replication. A fresh freeze must precede panel downloads.
The runners write new evidence in the working directory. The report
reads the archived evidence alongside its source.

```sh
python3 -B -m np.benchmarks.atlas20.binaryhall
python3 -B -m np.benchmarks.atlas20.panel.run freeze
python3 -B -m np.benchmarks.atlas20.panel.run fetch
python3 -B -m np.benchmarks.atlas20.panel.run run
```
