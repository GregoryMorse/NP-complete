# A checked parity refutation of crafted_n10_d6_c4_num9

The [Atlas 0.4 follow-up](../../benchmarks/atlas04/README.md#what-changed-in-04)
retains this pure RUP variant and adds a shorter trace with fresh variables.
The measurements below describe the original experiment.

**Both graph-isomorphism cases in the retired panel now have replayable
UNSAT proofs.** The new result is for GBD
`6ff70a3aaf261b35b0b072f454a756be`. The [compressed certificate](crafted_original.lrat.xz)
refutes the unmodified 42,048-variable, 11,133,828-clause input.
It contains 105,997 positive-hint RUP additions, no deletions and no new
variables. The maximum **added** clause width is 14. The input has wider clauses.

| Case | Generation | LRAT replay | Generator peak RSS | Additions |
|---|---:|---:|---:|---:|
| [Shuffled CFI](CFI_SUPPORT.md) | 2.841 s | 3.971 s | 24.0 MiB | 86,981 |
| Crafted GI | 2.722 s | 2.378 s | 209.8 MiB | 105,997 |

The [final measurements](support_routing.json) use medians of three cached
runs and maximum RSS across those runs. Both proofs were byte-identical
across repeats. Linux, GCC 11.5.0, C++17 with `-O3 -D_GLIBCXX_ASSERTIONS`,
one process tree at a time, low priority, 1,800,000,000 bytes per scope
and no swap. The [first run series](support_study.json) used a broader
activation rule. Results are exploratory on known inputs. Atlas defaults,
blind scores and all fresh panels remain unchanged.

## From 11 million binaries to ten equations

The [general engine](../../native_sat/support_engine.hpp) uses signed choice rows and binary
exclusions. The [projection code](../../native_sat/support_lift.hpp) applies to disjoint
choice rows, with neither sign allowed to have its opposite active.
It reads no instance name, graph metadata or known labeling.

| Stage | Live choices | Exclusions | Row widths × number of rows |
|---|---:|---:|---|
| Input | 42,048 | 11,133,388 | 24×24, 48×96, 64×64, 128×256 |
| Unary closure | 35,400 | 4,356,528 | 10×40, 12×12, 14×28, 16×24, 18×16, 64×64, 96×96, 128×160 |
| Conditional closure | 10,480 | 220,400 | 2×120, 32×320 |

The first compaction stays sparse. The second crosses the 12,288-slot
threshold, switches to bitsets and recomputes twins. All surviving choices
are distinct under the twin test at both points.

1. **Unary closure.** For a row with remaining choices, a blocker must
   exclude its first live choice. Test those neighbors against the rest
   and repeat. Four productive rounds and one stability check prove 6,648
   negative units, without pairs or deep search. This recovers the entire
   unit count seen in the earlier mixed search.
2. **Conditional closure.** Probe choices of rows of size 3–24. Assuming
   choice `x` first kills its binary neighbors. Whenever a row changes,
   remove choices that exclude every survivor. Queue their rows. An empty
   row or the loss of `x` refutes the assumption. Trace backward from that
   conflict. Each required intermediate loss of `y` yields the clause
   `(-x, -y)`. Under the negated goal, every alternative in its witness
   row is falsified by an original exclusion, a proved unit or an earlier
   conditional clause. The original row gives the final LRAT hint.
   Ten probes have eight failures. Repeating unconditional propagation
   after each failure removes 24,920 further choices.
3. **Boolean coordinates.** Where two binary rows have exactly a matching
   of forbidden pairs, selecting one choice forces a specific choice in
   the other row. The second literal of one representative row defines
   the coordinate. If false, its mate must hold by the row clause. For
   both values, propagate each link with explicit binary reasons.
   Ninety links connect 120 rows into 30 components of four. No assumed
   global exactly-one condition is needed.
4. **Parity projection.** A surviving wide option supports exactly one
   side of each of six selected binary rows. For each of the 320 wide
   rows its 32 patterns are exactly one parity class. There are ten
   distinct equations. For each forbidden valuation, assume the six bits
   and propagate the corresponding choices. Every original wide option
   is now blocked or already dead. Its row proves the width-six clause.
   The 320 new clauses certify the projection directly from the input.
5. **Cancellation.** Each coordinate occurs in exactly two distinct
   equations. Nine right-hand sides are zero and one is one, so adding
   all equations over GF(2) gives `0 = 1`. The proof compiler discharges
   this using ordinary RUP. It needs no external XOR rule, extension
   variables, or general-purpose CDCL search.

The [machine-readable projection](support_routing.json) records the signed
DIMACS literals in each equation. The only odd row has coordinates
252, 9547, 23442, 25886, 25935 and 25984.

### Accounting for the certificate

| Added clauses | Count |
|---|---:|
| Dead-choice units, including failed probes | 31,568 |
| Conditional exclusions used by those failures | 1,164 |
| Implications for binary coordinates | 210 |
| Projected parity clauses | 320 |
| RUP additions for nine parity merges | 72,735 |
| **Total** | **105,997** |

The last group includes two additional units, explaining the 31,570
unit lines in the complete file. The pinned `lrat-check` accepted the
proof and rejected a purported empty clause using only input clause 1.
The [independent Python replay](support_cdcl.py) checked all 105,997 lines
including the final contradiction, finding 105,997 distinct clauses and
304,658 distinct input premises.

For two parity tables with `s > 0` shared bits and `b` bits in the
symmetric difference, fix one forbidden boundary assignment. Branch
on the first `s-1` shared bits. At each leaf the two tables force opposite
values of the remaining bit. Cite those two clauses, then resolve the
branches in reverse order. This takes exactly `2^s - 1` additions per
forbidden boundary assignment. There are `2^(b-1)` such assignments
for positive `b`, and one for the final odd empty boundary.

Subset dynamic programming tries binary partitions for up to 12 equations.
The cost is the sum of child costs and the local count above, with at most
20 variables per merge. This is a bounded construction, with no global
optimality claim. It can stop without a verdict. The RR127/128 cubic
extended-resolution compiler remains available independently for other
inputs.

## Independent matching cross-check

The [matching diagnostic](support_hall_residual.py) infers candidate target
groups by joining each choice with the unique alternative it blocks in
another row, where that alternative exists. It checks every group is a
clique of actual exclusions, with no repeated source row. There are 440
groups for 440 disjoint rows. Each solution would therefore give a perfect
matching. A perfect matching exists in the relaxation. With respect to
one matching, keep matched edges and edges on alternating cycles.

| Round | After matching | After unary closure |
|---|---:|---:|
| 1 | 32,072 | 26,584 |
| 2 | 21,160 | 10,480 |
| 3 | 10,480 | 10,480 |

The [matching results](support_hall_residual.json) agree with the
certificate on the **exact set of 10,480 surviving signed choices**.
The comparison removes the unit losses in the certificate's initial
support section, stopping before projected parity clauses. This provides
a second explanation for the reduction. Matching contributes no premises
to the proof.

## What the regression showed

The initial [retired census](support_study.json) uses the RR131 inputs.
There are 52 routing observations, 50 units-only searches, and 24 further
searches with row prioritization where RR131 truncated extraction. The two
Cryptography-Simon inputs are screen-only controls. The reported screen
time excludes process startup.

* **Activation.** RR131's retained exclusions per row were 117,400 and
  25,303 for GI. Eighteen other inputs exceeded 1.5, with a maximum of
  28.88. That statistic requires extraction. The first screen instead
  required at least 64 clauses per declared variable and at least 75%
  binaries in a sample of up to 4,096 clauses or 65,536 tokens. Two
  hypertree inputs had all-binary prefixes and cost 2.99 and 2.85 seconds
  despite sparse retained graphs.
* **Revision after inspecting those misses.** Skip automatic extraction
  when declared variables exceed the 150,000 signed-slot budget. After
  extraction, skip deeper work on a truncated graph or fewer than 64
  distinct exclusions per retained row. The [recheck](support_routing.json)
  admitted only the two GI inputs. The largest measured in-process screen
  was under 1 ms. This rule can miss useful structure in arbitrary inputs
  and needs a new evaluation before any default change.
* **Selection.** The priority experiment indexes binary incidence first,
  preferring rows where every literal participates, then some, then none.
  On truncated `09befe1f` the unit count rose from 854 to 906. On
  `b27017ca` it rose from 134 to 175. Rooks retained 46,273 exclusions
  instead of 13,816 without yielding a unit. Sudoku, school timetabling,
  edge matching and Hamiltonian cycle also yielded no units.
* **Units-only continuation.** The [eight paired trials](support_unit_pairs.json)
  used CaDiCaL 3.1.0 at five seconds for each residual or original solve.
  The four cases with units used seed 0. Both Hamiltonian controls used
  seeds 0 and 2. No new solve resulted. On `22df1827` the units-only path
  left the input untouched and retained the seed-2 SAT result lost when
  adding 27 binaries. This isolates an effect of changing the input but
  cannot attribute it to watched-literal costs or any specific heuristic.
* **Memory.** On crafted GI the [streaming reducer](support_reduce.cpp)
  discarded 6,776,860 satisfied clauses and shortened 216. It wrote
  4,356,968 residual clauses in 0.737 seconds, separate from proving the
  units and from the CDCL budget. The original run hit the memory cap,
  the residual timed out, and the standalone projection closed the case.
  Both runs on `09befe1f` hit the cap.

The [residual handoff](support_residual.py) restores unit assignments for
SAT and checks every original clause. For UNSAT, prove each shortened
clause using the corresponding units and original clause. Delete superseded
clauses and units, map unchanged clauses before shortened clauses, and
translate the suffix's signed LRAT references in order. Only an independent
replay on the original input can give a verified refutation.

## Reproduction and limits

Use the [retired input setup](SUPPORT.md#reproduction) from the repository
root. The archived proof needs only the original CNF and a text LRAT
checker. Use new paths for all generated files.

```sh
dir=np/research/neon
bin=np/tmp/native-sat-v1
cnf=np/tmp/blind25/inputs/6ff70a3aaf261b35b0b072f454a756be.cnf
xz -dc "$dir/crafted_original.lrat.xz" > archived.lrat
"$bin/lrat-check" "$cnf" archived.lrat
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -D_GLIBCXX_ASSERTIONS "$dir/support.cpp" -o support
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$dir/support_reduce.cpp" -o support-reduce
./support "$cnf" fresh.lrat auto || test "$?" -eq 20
cmp fresh.lrat archived.lrat
python3 -B -m np.research.neon.support_cdcl "$cnf" fresh.lrat
./support "$cnf" units.lrat units
python3 -B -m np.research.neon.support_hall_residual "$cnf" units.lrat --compare-lrat fresh.lrat
ATLAS_SUPPORT="$PWD/support" python3 -B -m unittest np.research.neon.test_general_support
```

| Mode | Work requested |
|---|---|
| `gate` | Header and sample only. May return without reading the whole file. |
| `units` | Bounded unary sweeps in original row order. No pair or lookahead pass. |
| `priority` | Unary sweeps with incidence-prioritized selection. |
| `lift` | Try disjoint-row conditional propagation and parity projection after unary sweeps. |
| `auto` | Apply the screen. On qualifying graphs try projection for disjoint rows and RR131 support search for overlapping rows. |
| `0`–`3`, `scan` | Original RR131 behavior, default `3`. |

Treat exit 0 as UNKNOWN and exit 20 as a candidate refutation requiring
replay. A partial certificate can include useful additions. For an
independently checked units-only prefix the residual command is

```sh
python3 -B -m np.research.neon.support_residual "$cnf" units.lrat \
  ./support-reduce "$bin/cadical" "$bin/lrat-check" joined.lrat
```

The [initial study](support_study.py) and [units-only comparisons](support_unit_pairs.py)
used the source at commit `3179fb0`. Run the following in a user systemd
environment with cgroup v2. The last command uses the current build and
the archived initial report to test the revised screen.

```sh
python3 -B -m np.research.neon.support_study ./support study_files study.json
systemd-run --user --scope -p OOMPolicy=continue -p MemoryMax=1800000000 \
  -p MemorySwapMax=0 -- nice -n 15 python3 -B -m np.research.neon.support_unit_pairs \
  study.json study_files ./support-reduce unit_pairs.json
python3 -B -m np.research.neon.support_routing ./support "$dir/support_study.json" \
  routing_files routing.json
```

| SHA-256 | Value |
|---|---|
| Original DIMACS | `fa5f798fc77e1949b6813dfccfa11d0e924c0ad4d3fc24c8962081a26e118f30` |
| Uncompressed LRAT | `3caaec11808d8b760a2c78f15af1e371a8073a5f9bc4a1c1bb907237467a6c74` |
| Compressed LRAT | `57c8bf2aad5912f22790cfcf36d1cc6b2bec6acb71be966ea7e9adda1f9e0657` |

This establishes one upper bound on proof size and a reproducible extraction
on a retired benchmark. The approach combines established support filtering,
conditional probing, parity and resolution ideas. See the [RR131 prior-art
discussion](SUPPORT.md#prior-art-and-scope). Priority for the particular
combination remains open. The results imply no general bound for graph
isomorphism. The revised 0.4 activation rule was subsequently tested in
the [60-family evaluation](../../benchmarks/atlas04/RESULTS.md).
