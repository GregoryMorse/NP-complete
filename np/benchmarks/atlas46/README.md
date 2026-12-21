# Study 46 · Carry counts across unlike multiplier circuits

The [study 45 experiment](../atlas45/README.md) proved local identities
without connecting either pair of compared outputs. Here the certificate
ends in the empty clause on each **original** competition CNF. Each miter
constrains one output bit. Neither proof asserts full-word equivalence on
an unconstrained pair of circuits.

| Retired case | Unsigned bit (from 0) | Additions | ASCII bytes | Generate | lrat-check | Strict replay |
|---|---:|---:|---:|---:|---:|---:|
| [0811f761](product13.json) | 15 of 13 × 13 | 527,147 | 25,798,107 | 6.42 s | 0.48 s | 4.16 s |
| [c7449e5b](product16.json) | 27 of 16 × 16 | 4,383,890 | 256,108,993 | 232.90 s | 4.26 s | 37.59 s |

Both are **offline, layout-specific** results. Only the smaller proof
fits the earlier 60 s solver budget in this Python implementation.
These trials leave Atlas defaults and the historical scores unchanged.
There was no fresh panel, backend change or CDCL suffix.

## What the two miters compare

[The census](cones.json) follows signed gates before unit propagation.
It assumes the topological DIMACS ordering of these files and checks
the AND and parity templates. It tests both operand signedness choices
on 4,096 seeded pairs and three boundary patterns. The unique matching
bit in that sample guides discovery. Soundness comes from replay.

* **2023, `multiplier_13bits__miter_15`.** The 52 source wires include
  26 pairs tied by two opposite implications each. The copies therefore
  have 26 independent input positions. The compared cones contain 1,181
  and 1,203 variables and share zero internal wires. All 123 direct
  product coordinates in each cone match after identifying the aliases.
  Column zero is outside both fan-ins. We also include its two equal
  products in the induction. [The compiler](run.py) proves both
  implications at each of these 124 pairs and reduces through bit 15
  using two- and three-input cells. Column 7 produces seven carry wires
  on one side and nine on the other. The last two implications equate
  `-1230` and `-3090`, contradicting units `1230` and `-3090`.
* **2026, `bdoawm_28_4.sanitized`.** Unit `2926` enables a disagreement
  between wires 1379 and 2925. Both cones use the same 32 inputs.
  The first has 28 direct products and the second 248, with 27 shared
  coordinates. The first cone uses eight overlapping radix-4 rows and
  a final unsigned correction. On the direct side two low products are
  absent as separate wires. We introduce them as fresh AND definitions.
  Several low sums have been optimized away. [Five intermediate carry
  checks](gates.py) at columns 4, 8, 16, 24 and 26 reconnect the simple
  arithmetic recurrence to grouped carry logic. Each checks that two
  contributions are mutually exclusive and their disjunction equals the
  chosen wire. We make no claim about a named prefix-adder architecture.
  The last two implications equate 2925 and 1379. Splitting on 1379
  now refutes the original disagreement.

## RR204 · A shared count at each column boundary

Use a unary threshold register within a column. Port `t` means the count
is at least `t`. Appending a bit chooses between old ports `t` and `t-1`.
Port zero is true and out-of-range ports are false. Fresh mux definitions
have only tautological opposite-pivot resolvents. The [transport code](transport.py)
uses two small transformations.

1. To exchange adjacent inputs, build a new intermediate layer. Reprove
   the second layer's transition clauses on its **old output wires** by
   splitting on the two inputs. The entire suffix survives untouched.
2. Keep the emitted carries first, with each threshold duplicated to
   represent twice the count. Bring the next compressor's inputs to
   the front of the pending list by adjacent swaps. Prove its truth
   table over signed pins, append one carry to the carry register,
   and append its sum to the doubled register. Reprove the old block's
   final ports using this new last step. A half adder may need one
   more port, in which case that port has to be proved false.

After all cells, each chain represents `s + 2C`. Equality of the two
terminal vectors gives equality of the carry counts on even ports.
The odd ports determine the low bit. Use the carry links to start
the next column. No permutation between individual carry outputs
is assumed. The [Lean lemmas](../../formal/NPFormal/ColumnTransport.lean)
reuse RR203 to prove this boundary step, the threshold arithmetic
and the conservation laws below. They do not verify Python, discovery
or the LRAT checker.

### Cost of the certificate

For a fixed schedule, each adjacent exchange or bounded-arity fold
costs O(M) additions for at most M ports. For O(M) cells on O(M)
live terms one column can use O(M²) adjacent exchanges. This gives
a conservative O(M³) addition bound for that part of the column
proof. For O(n) such columns with M = O(n) this is O(n⁴). The 13-bit
run made 2,523 swaps for 232 cells. The 16-bit run made 13,653 swaps.
A bound of O(n³) for a whole product would require more control over
the movement cost. These bounds exclude discovery, deriving the local
gate facts and case splits on lookahead logic. They are neither runtime
nor optimality claims.

## RR205 · A local radix-4 exchange

For a multiplier group starting at even position `k`, write `l,m,n`
for the preceding, current and next bits, using zero below position 0.
The signed digit is `l + m - 2n`. At offset `j`, let `a,b` be the current
and preceding multiplicand bits (zero outside the word). Select `a`
if `l ≠ m`, otherwise select `b` if `m ≠ n`, otherwise zero. XOR this
selection with `n` to obtain the recoded bit `D`. Put
`R(x) = x AND majority(l,m,n)`, `U = al`, `V = am`, `W = bn`.
The five-bit identity checked in Lean is

```text
R(b) + U + (V + W + 2n) = n + (D + 2(R(a) + W)).
```

Suppose two counts agree after adding suffixes `G` and `F` respectively.
Replacing them by `X` and `Y` preserves equality if `F + X = G + Y`.
Here the direct side removes `n` and the recoded side removes `R(b) + U`.
The parenthesized expressions give the new suffixes. At offset zero,
move `n` from the removed suffix to the recoded addends. Duplicated
bits cross into the next column with unit weight. In particular `W`
becomes the overlapping `U` for the next group. The last overlap feeds
the extra unsigned row at position 16.

[The bridge](booth.py) checks each replacement by propagating the
actual pins for at most five controlling input bits, then deriving
threshold implications in both directions. Two sign extensions end
together at column 19. Each sign plus its complement contributes one,
so a single constant correction continues to the next column. Later
columns alternate a retiring sign and an explicit one. The first
development runs exposed a missing predecessor hint and a shifted
row index at this transition. The final generator uses an explicit
(column, row) wire map and the full local predecessor range.

The signed-gate cuts and [simulation proposals](propose.py) are
untrusted. The comparison wires, operand offsets, carry checkpoints,
some splits and the last XOR schedules use facts about these layouts.
The core can handle unequal compressor groupings. Discovering these
interfaces on renamed or unrelated circuits remains open.

## Validation and reproduction

Single runs on Linux used one idle core per job, low priority, an 8 GB
decimal cgroup ceiling and no swap. Generation includes arithmetic
discovery and writing the proof, starting with the parsed input in
memory. The two replay times are separate. `lrat-check` required a
successful exit and an explicit `VERIFIED`. [Strict replay](../atlas33/strict.py)
checks every addition including empty-hint steps and all opposing RAT
targets. There were no deletions.

| Proof | RUP | Non-vacuous RAT | Vacuous RAT | Fresh variables |
|---|---:|---:|---:|---:|
| 13-bit | 394,966 | 97,584 | 34,597 | 34,564 |
| 16-bit | 3,311,276 | 794,297 | 278,317 | 276,921 |

The [receipts](receipts.json) lock source and transfer hashes. Both
compressed archives passed a second replay with both checkers.
The JSON records include original CNF, proof and checker digests, the
two implication IDs per column and the terminal step counts. The
first column of the recoded case uses a shared wire and needs no
implications. Per-column counts omit setup, any transfer definitions
materialized as the column is requested, and the final contradiction.
The total includes them. The 13-bit trace regenerated byte for byte.
Tests also reject a corrupted RAT target list, a changed output unit,
an inverted compressor carry and a non-conserving exchange.

From the repository root, the small tests and arithmetic build need
neither downloaded competition files nor solver binaries.

```sh
python -B -m unittest np.benchmarks.atlas46.test_evidence np.benchmarks.atlas46.test_transport
(cd np/formal && lake build NPFormal.ColumnTransport)
```

Run the following on a machine with memory for the proof checkers.
The source cases and hashes come from the [study 43 lock](../atlas43/README.md).
Use a fresh output directory for each pair of runs. Keep the two uncompressed
files outside source control. The optional `ATLAS46_KEEP` path must
not already exist. Leaving it unset uses a temporary proof file.

```sh
python -B -m np.native_sat.build --dependencies-only --fetch --jobs 2
python -B -c 'from np.benchmarks.atlas45.inputs import fetch; fetch(1); fetch(111)'
python -B -m np.benchmarks.atlas46.diagnose
export PYTHONPATH="$PWD"
mkdir -p np/tmp/atlas46-run
cd np/tmp/atlas46-run
for n in 13 16; do
    ATLAS46_KEEP=whole$n.lrat python -B -m np.benchmarks.atlas46.run "$n"
    xz -T1 -2 --keep whole$n.lrat
    python -B -m np.benchmarks.atlas46.replay "$n" whole$n.lrat.xz
done
```

`diagnose` regenerates `cones.json` alongside the module. Each `run`
writes a JSON record to the working directory. `replay` accepts either
text LRAT or its xz copy and checks the uncompressed digest and counts
against the committed records. For the locally retained archives, run
`python -B -m np.benchmarks.atlas46.replay 16 np/tmp/atlas46/whole16.lrat.xz`
from the repository root, and likewise for 13. The full traces are
regenerable artifacts and are excluded from Git.
