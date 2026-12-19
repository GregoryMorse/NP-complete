# Atlas 2.0 on unseen interval submissions and live choice constraints

**Three new inputs, three verified UNSAT answers.** The static signed Hall
pass closed every remaining interval-matching submission in the public
snapshot. The experimental live driver produced real guarded clauses on
one retired graph, but none of the observed proofs needed a derived CDCL
premise. Keep static Hall enabled and the live driver opt-in.

## Previously unused submissions

The [GBD family snapshot](https://benchmark-database.de/?context=cnf&family=interval-matching)
contained 23 records. We removed every GBD ID or isomorphism hash already
in the [long study](../atlas13/RESULTS.md). All three remaining entries
were labelled `unknown` and listed under `submissions_2023`, outside the
Main Track. This describes the snapshot and makes no priority claim.
The [plan](transferplan.json) locked the complete remainder, binaries,
runner, seed and limits before fetching the CNFs. The [input lock](transferinputs.json)
records both compressed and decompressed hashes. This is generalization
to new instances in a family used for development.

| Submission | Necessary demands / slots | LRAT additions | Proof bytes | Solve ms | Replay ms |
|---|---:|---:|---:|---:|---:|
| [intervals728](https://benchmark-database.de/file/493b58a97c1163e322d83b43ee56ca7a) | 44 / 43 | 18,649 | 1,037,126 | 24.18 | 32.54 |
| [intervals599](https://benchmark-database.de/file/84491ba01fca2e9175200b682db72be5) | 51 / 50 | 29,660 | 1,550,638 | 38.63 | 44.74 |
| [intervals435](https://benchmark-database.de/file/9ccc46595ac115a637d8cc23cbbb8960) | 73 / 72 | 76,041 | 4,743,827 | 83.54 | 115.84 |

Times are per-instance medians of the three frontend runs, including
launch and proof writing. Each input produced one identical proof digest
across the three configurations. The nine 2.0 runs ended before backend
selection. They represent **three independent instances**. The pinned
`lrat-check` accepted every trace against the unmodified input.

[All 18 trials](transfer.json) paired the frozen 1.3 frontend (`567bce8`)
and current 2.0 frontend (`8ea79ad`) with CaDiCaL 3.1.0, Kissat 4.0.4 and
AE-Kissat-MAB. One CPU per run, 4 GB decimal without swap, seed zero,
1 s frontend within a 300 s wall limit, 600 s check limit. The earlier
frontend timed out on intervals599 and returned UNKNOWN on the other
two. All nine 1.3 fallbacks timed out. We disabled rewrites and live
probes on both sides to isolate frontend transfer. The 1.3 executable
matches the long-study digest. These are separate trial conditions from
the original 12 GB full pipeline.

The [runner](transfer.py) uses binary LRAT or DRAT on untouched CDCL
fallbacks with Linux file advice on complete 64 MiB proof blocks.
Structural proofs use text LRAT. No fallback completed here, so this
panel supplies no new evidence about binary checking speed. It measures
the gain from the frontend. The paired configurations ran concurrently
on an otherwise lightly loaded server. This is a feasibility study.

### Independent combinatorial check

The [Python audit](witnesses.py) independently formed cliques of signed
binary exclusions and recovered [the deficient sets](witnesses.json)
by bipartite matching. Each required row needs one slot. Every pair of
choices assigned the same slot is mutually exclusive. In each witness
there is one more row than available slots. In intervals728 and
intervals435 there are 74 and 85 pairs of rows with disjoint slot sets
inside the witness. Both cases require their two singleton demands.

For each of the 44 + 51 + 73 demands, delete just that original clause.
A complete signed model passed all remaining original clauses and
falsified the omitted one. The 168 deletion checks establish individual
necessity of these demands in the full input. They do not establish that
every binary exclusion is necessary or that the LRAT proofs are minimal.
Together with the [20 retired cases](README.md), this accounts for all
23 interval entries in the recorded snapshot.

## Did search reveal a new Hall or parity proof?

The [80-run diagnostic](choice.json) uses eight retired inputs. The
manifest for `ba773277` describes a factorization file despite the
graph-coloring label. We omitted it and used three actual graph-coloring
files. The three graphs and one interval instance are **positive controls**
already solvable by the static frontend. The first four cases below were
unresolved in the 1.0 evaluation.

| Input | Observed by screen / variables | Initial root | All observed at depth 4 and 8 | Screened to 8 |
|---|---:|---|---|---|
| Cardinality `166e1e5a` | 0 / 851 | Miss | Miss | Detached |
| Scheduling `37202173` | 0 / 12,159 | Miss | Miss | Detached |
| Social golfers `337ee3de` | 1,260 / 11,244 | Miss | Miss | Miss |
| Sudoku `7fe153ce` | 0 / 842,026 | Empty filter | Timeout | Detached, timeout |
| Coloring `6ddda968` | 14,640 / 25,920 | Clique | Clique at root | 21 clauses, UNKNOWN |
| Coloring `981b0e85` | 600 / 1,150 | Clique | Clique at root | Clique at root |
| Coloring `ff706804` | 3,000 / 5,800 | Clique | Clique at root | Clique at root |
| Interval `18416a9a` | 2,527 / 2,568 | Component | Component at root | Component at root |

For each case we compared plain tracing, an initial unobserved probe at
conflict zero with a one-conflict stop, and four observer/active pairs.
Those pairs used no observed variables, all variables with depth 4 or
8, or screened variables with depth 8. Each pair shared CPU affinity.
The [driver](choice.py) scheduled the root and successive prefixes at
10k, 50k and 200k conflicts, with duplicate nonempty guards suppressed.
The conflict stop was 205k and the process limit 55 s. Each scope had
4 GB without swap. Cooperative per-probe limits were 250 ms, or 2 s
on inputs with more than 250k clauses. These bounds sample prefixes
on the actual trail. They provide no exhaustive depth bound.

* 15 runs produced independently checked refutations, 56 returned
  UNKNOWN, and nine Sudoku runs timed out. Among active probe records
  there were 36 hits, 181 misses, two caps and two interrupted scans.
  Misses include empty filters. No active run closed an input that
  failed the initial probe.
* The late root-only arm missed all four positive controls. Observing
  all variables preserved enough original clauses for a **root** hit
  at the first milestone in all eight depth-4 and depth-8 control runs.
  Observation changes search and preprocessing. A late hit alone is
  insufficient evidence of learning.
* With screening, no propagator was attached on cardinality, scheduling
  or Sudoku. On the first two, conflict and decision counts matched the
  plain tracer. Screening still costs time, including 412 ms on Sudoku.
  The tracer and live database remain active even without a propagator.
  On social golfers, 612 candidate triples led to no new clause.
* The [six-run Sudoku follow-up](sudoku.json) stopped at 10,500 conflicts
  with 8 s per scan and 150 s per process. All 15 active scans completed,
  including depth eight. No candidate clauses survived the large-input
  filter. This is a coverage gap. It leaves full-database reasoning on
  that instance untested. All paired decision and conflict counts match.

### The 21 real guarded clauses

On `6ddda968`, the screened driver first fired at conflict 10,001
under decisions `20 86 1199`. It derived the clause `-20 -86 -1199`
with 72,036 additions. Across the three milestones it supplied 21
clauses spanning depths 1 through 8 with 1,225,519 structural additions.
The [bridge](../../native_sat/live/main.cpp) walks the hint dependencies
of the discharged clause backwards to its live premises, including
negative RAT targets. **All 36 hits used only original premises.**
This is a property of the generated traces. It does not exclude other
proofs using learned clauses or an indirect influence on the trail.

The screened run stopped at UNKNOWN after 32.12 s versus 17.99 s for
its observer. Its partial trace occupied 230,089,904 bytes. To check the
prefix, [replay.py](replay.py) reproduced every guard, scan outcome,
premise total and step count, then appended the independent initial
refutation with disjoint proof labels and fresh variables. No axioms
were added. The checker [accepted the combined trace](replay.json) and
rejected a control with the first discharged clause's hints removed.
This replay certifies the prefix separately. It adds no solve to the
experiment.

**Decision.** Defer an event-driven index. Before paying to maintain
one, look for a retired instance where a learned unit or binary appears
on a successful proof frontier and the initial scan misses. The existing
[synthetic controls](LIVE.md) show that this mechanism can work.

## Large safety input

[Five fresh trials](tuning.json) used `5a72cb58`, 12 GB decimal per
no-swap scope, seed zero, binary LRAT, 64 MiB file advice and 300 s.

| CaDiCaL 3.1.0 options | Result | Seconds | Peak child RSS, GB |
|---|---|---:|---:|
| Default | OOM | 155.60 | 11.961 |
| `--reduceint=5` | OOM | 95.97 | 11.961 |
| `--elim=false` | OOM | 155.70 | 11.961 |
| `--arena=false` | Timeout | 300.51 | 11.906 |
| All three | OOM | 174.84 | 11.961 |

Disabling the arena kept the process alive through the limit while
writing 3.23 GB of partial proof. The cgroup still peaked at 11.998 GB.
None of these settings recovered a verified solve. Keep the existing
backend defaults. The [binary study](LIVE.md) separates child RSS
from cgroup charges and explains why file advice alone is insufficient.

## Reproduction

To rebuild just the three portable proofs, use the [native frontend
build](../../native_sat/README.md) and pinned checker. In a checkout
with the recorded results, this command retrieves missing originals,
verifies the input and proof digests, independently checks every
certificate, and creates a fresh ZIP with replay instructions.

```sh
python -B -m np.benchmarks.atlas20.certificates interval-proofs.zip
```

For the full handoff comparison use the clean Linux layout in
[LONG.md](../atlas13/LONG.md). We used GCC 11.5.0, Python 3.12.7,
the compiler prefix mapping in [build_long.sh](../atlas13/build_long.sh),
its `build_front` function on the 1.3 source tree in `old/` and
`python3 -B -m np.native_sat.build --frontend-only` for the current
frontend. Build the [decoder](decode.cpp) with
`g++ -O3 -std=c++17 np/benchmarks/atlas20/decode.cpp -o decode`.
The current frontend includes the RR157 source refactor. The plan
pins its executable separately from the earlier RR156 run.
The runner requires cgroup v2 and user systemd scopes. Allow 18 CPUs
(IDs 92–109 on this host), 72 GB maximum aggregate scoped memory and
enough scratch for unfinished proofs. Check host availability first.
The selection step requires the original metadata snapshot hash.
Use the [recorded plan](transferplan.json) for historical data if the
database changes. Run each study separately in a fresh directory.

```sh
python3 -B -m np.benchmarks.atlas20.transfer plan
python3 -B -m np.benchmarks.atlas20.transfer fetch
python3 -B -m np.benchmarks.atlas20.transfer run
python3 -B -m np.benchmarks.atlas20.witnesses
```

For the retired study, cache the eight [inputs](choice.json) and
the single [safety case](tuning.json) under the pinned GBD IDs in
`np/tmp/blind25/inputs/`. The solver and checker hashes match the
[earlier build](../atlas13/long_freeze.json). The diagnostic driver
uses the current live source. It can use CPU IDs 64–87 and up to 96 GB
across the 24 lanes. The memory study uses 44–48, up to 60 GB in total.
The Sudoku follow-up uses 58–60. Adapt affinities to the host.
Only run the memory and live studies concurrently if the aggregate
cap stays under half the host and the host is free. The replay needs
the working-directory `choice.json` generated by the first experiment.

```sh
python3 -B -m np.native_sat.build --live-only
python3 -B -m np.benchmarks.atlas20.choice
python3 -B -m np.benchmarks.atlas20.sudoku
python3 -B -m np.benchmarks.atlas20.replay
python3 -B -m np.benchmarks.atlas20.tuning
python3 -B -m unittest np.tests.test_native_live np.benchmarks.atlas20.test_choice
```

The timing and probe caps are machine dependent. Offline tests read
the checked-in JSON. The commands above write new results in the
working directory. No benchmark inputs or generated proof files are
needed to run the offline evidence tests.
