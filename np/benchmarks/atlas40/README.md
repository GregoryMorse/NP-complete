# Atlas 3.4 on unseen independent-set graphs

**30/32 verified UNSAT decisions versus 8/32 on frozen 3.3.**
All 22 gains used conditional clique partitions. The two remaining
misses are the line graphs of the complete graphs on 11 and 13
vertices. Neither frontend decided any of the 32 SAT controls.
Both versions used the same signed exact-count encoding, base screen
and proof window. There was no CDCL fallback.

## Results

| Graph family | 3.3 UNSAT | 3.4 UNSAT | Gains | Losses |
|---|---:|---:|---:|---:|
| Binomial | 0/4 | 4/4 | 4 | 0 |
| Cubic cycle plus matching | 0/4 | 4/4 | 4 | 0 |
| Geometric | 4/4 | 4/4 | 0 | 0 |
| Toroidal grid | 0/4 | 4/4 | 4 | 0 |
| Line graph of an odd complete graph | 0/4 | 2/4 | 2 | 0 |
| Random blocks | 0/4 | 4/4 | 4 | 0 |
| Disjoint wheels | 0/4 | 4/4 | 4 | 0 |
| Bridged cliques | 4/4 | 4/4 | 0 | 0 |

All eight common refutations used the original prefix rule, with
identical proof hashes. The 22 new solves took **3.27–39.54 ms**
including launch, with a median of **10.02 ms**. Their proofs contained
5,219–262,298 additions each and 1,331,490 total. The 30 distinct
traces across both arms passed lrat-check and independent strict
replay, with 1,375,568 additions. No completion extension was granted.

| Arm | Verified SAT | Verified UNSAT | Unknown | Timeout |
|---|---:|---:|---:|---:|
| 3.3 | 0 | 8 | 54 | 2 |
| 3.4 | 0 | 30 | 33 | 1 |

The two versions timed out on the 112-vertex SAT block case. The
older frontend also timed out on its UNSAT neighbor. Both remaining
3.4 UNSAT misses returned unknown within the screen. Times are
single observations, with no speedup estimate from repeats.

## What was held out

The [protocol](PLAN.md), generator, fixed seeds and runner were
published in `22e40ae` before generating the graphs. Both binaries
were already frozen. A different sorted degree sequence for each graph
certifies pairwise non-isomorphism. Vertex counts range from 21 to
112, excluding both public graph orders. The test deliberately includes
families with small components. It measures **transfer to new graphs
within a known encoding**. It cannot estimate a competition-wide gain.

[The generator](generate.py) computes the maximum A by independent
bitmask deletion and component splitting. The recurrence compares
selecting and skipping the first remaining vertex. When that vertex
has degree at most one, some optimum contains it by exchange. It uses
no clique bound. On every graph a checked size-A set gives a full
SAT witness, verified before and after signed shuffling. A second CNF
asks for A+1. The two UNSAT labels without LRAT are based on the
reference recurrence. They receive zero solver credit. All thresholds
and both neighbors were retained.

The two line-graph misses identify a useful follow-up. Selecting
mutually nonadjacent vertices there selects disjoint pairs of original
vertices. The bound follows from counting endpoints. A reusable
extension would have to recover that incidence relation and certify
it from the actual CNF. This panel is now retired.

## Reproduction

The [manifest](graphs40.json) includes the graph seeds, set witnesses
and final CNF digests. The field named `gbd` holds local IDs prefixed
with `local-` for the common runner. These synthetic cases do not have
public database IDs. [Raw results](results40.json) include all 128
trials. The graph generator was replayed independently of the timing
run, reproducing all 64 entries including digests.

Use the [study 39 binary setup](../atlas39/README.md#reproduction).
The [runner](run.py) checks both binaries, controller and lrat-check
against their recorded digests. With an idle CPU 36 and fresh root
output paths, use

```sh
(ulimit -v 3500000 && nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas40.run)
python3 -B -m unittest np.benchmarks.atlas40.test_evidence
```

The offline checks also compare the reference recurrence to direct
enumeration on all 1,024 labeled simple graphs of order five.
