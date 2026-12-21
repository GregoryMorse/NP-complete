# Atlas 3.3 independent-set holdout

**No incremental decisions.** Both frontends scored **0/4** across
three repeats. Every UNSAT input completed discovery without a proof.
The SAT inputs reached the 100 ms cutoff. No arm requested an extension.
The [predeclared experiment](PLAN.md) measured structural decisions
only. A CDCL fallback could still decide these formulas.

## Frozen comparison

The [selector](select_cases.py) reproduced study 35 using the seven
pinned GBD snapshots, then took every unused eligible independent-set
isohash. The [four identities](selection.json), runner and binary
hashes were committed at `60e985b` before the formulas were fetched.
The [input lock](inputs.json) was written before trials. All 36 trials
are in [fresh.json](fresh.json). No tuning or replacement followed.

| GBD prefix | GBD status | Graph | Required k | 3.2 ms | 3.3 ms | 3.3 without completion ms | All outcomes |
|---|---|---|---:|---:|---:|---:|---|
| 2b032f8a | SAT | ZC-512 | 60 | 101.8 | 112.0 | 112.5 | timeout |
| ff9e9b01 | SAT | ZC-512 | 61 | 103.7 | 112.6 | 112.2 | timeout |
| a6ed647f | UNSAT | ET-256 | 55 | 75.7 | 83.0 | 84.1 | unknown |
| 46d75199 | UNSAT | TC-256 | 64 | 83.8 | 93.2 | 93.1 | unknown |

Times are medians over three serial runs in randomized order on CPU 36.
Elapsed process time includes launch and any deadline cleanup. The
two completed misses cost 7.3 and 9.4 ms more at the median on 3.3.
Neither comparison had any gains or losses, and no proof or model was
submitted for checking. The two SAT labels come from metadata.

After scoring, [exact comparison](graphs.py) of the indexed adjacency
lists showed that all four CNFs use graphs from the retired sample.
The [graph groups](graphs.json) contain three recurring graphs and
one additional retired graph. For example, 46d75199 has the same
edges as the two TC inputs solved at k = 68 and 71 in
[study 37](../atlas37/README.md). The new test changes the count
to 64. Consequently the evidence concerns transfer across thresholds
on familiar graphs. It cannot establish generalization to new graphs,
families or an unstratified competition suite.

## Why more clique search cannot help here

A rank proof needs a partition into h < k cliques. After freezing the
results we reconstructed the counter clauses and extracted the original
exclusion graph using [study 36's verifier](../atlas36/audit.py).
The [saved integer weights](bounds.json) give an independent lower
bound on h. For nonnegative weights it suffices to check all maximal
cliques, since each clique extends to one. If their maximum weight is
B and the whole graph has weight W, summing over any partition gives
W ≤ hB.

| Graph | Edges | Maximal cliques | W | B | Necessary h | Allowed h |
|---|---:|---:|---:|---:|---:|---:|
| ZC-512 | 6,912 | 1,004 | 6,874,997 | 100,002 | ≥69 | ≤59 or ≤60 |
| ET-256 | 1,664 | 664 | 5,773,328 | 100,000 | ≥58 | ≤54 |
| TC-256 | 1,312 | 532 | 6,366,670 | 100,001 | ≥64 | ≤63 |

[Lean](../../formal/NPFormal/CliqueDual.lean) proves the partition
inequality and checks the numerical inequalities given these weights
and clique caps. [Replay](bounds.py) checks the source hashes, full
counter clause multisets, every integer and maximum over the enumerated
cliques. These graph-specific checks are in Python. SciPy proposed the
weights offline and is unnecessary for replay or solving.

This rules out a single deficient partition of the input graph on
all four cases. It says nothing about stronger graph arguments,
branching on selections, or the correctness of the benchmark labels.
The most informative next control would be TC-256 at k = 64, where
the lower bound excludes the required 63-clique partition by one.
A different proof would be needed even with unbounded search time.

## Reproduction

Use the [study 37 build](../atlas37/README.md#reproduction) and its
29 cached formulas for graph comparisons. To regenerate the metadata
selection in a fresh directory, call `select(paths)` from
[select_cases](select_cases.py) with the seven pinned HTML paths in
ascending year order and compare the returned object to selection.json.
The module's command-line entry point creates a new file exclusively.

The timing run requires fresh root-level inputs.json and fresh.json
paths. It pins the old and new binaries and the checker, downloads
the selected inputs into the project cache, and saves their hashes
before solving. Check the resulting input hashes against the archived
ones. For the offline checks use the same verified cache.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(ulimit -v 3500000 && nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas38.run prior-front)
python3 -B -m np.benchmarks.atlas38.bounds
python3 -B -m np.benchmarks.atlas38.graphs | diff - np/benchmarks/atlas38/graphs.json
python3 -B -m unittest np.benchmarks.atlas38.test_evidence
(cd np/formal && lake build NPFormal.CliqueDual)
```

The archived-evidence tests work without the original formulas.
Only `bounds --generate` requires a scientific optimization package.
The four formulas are now retired. Future selections should also
exclude [this input lock](inputs.json) and account for graph reuse.
