# Atlas 0.7 experiments on interchangeable SAT blocks

**One additional retired benchmark now has an independently checked
refutation.** On relativized pigeonhole (`cb950b9a`) the 50-block chain
with CaDiCaL took a median 1.186 seconds to solve and assemble its proof.
LRAT checking took a further 1.307 seconds. All three seeds verified.
[All five engines](../atlas04/RESULTS.md#L76) had timed out at 60 seconds
on this input in the earlier panel. This targeted experiment leaves the
original score unchanged. No new blind input was used.

## The paired comparison

We screened the [same 20 retired families](../atlas06/cases.py). Three
had eligible blocks. [Initial discovery](census.json) found a group of
five 50-bit rows on relativized pigeonhole. A development probe with
that group timed out on both backends at six seconds. We inspected
the incidence pattern and expanded the detector before the
[final census](final-census.json). This found 50 ten-bit blocks on
the same input. The first detector and the expanded detector found
the same group sizes on FPGA routing and pigeonhole.

The table reports verified UNSAT answers out of three seeds per cell.
The [90 raw records](results.json) include solver, proof, and checksum
metadata. [Mode definitions and exact proof sizes](../../native_sat/rewrite/CHAIN.md)
explain the comparisons.

| Family | Backend | Stock | One bit, one pair | All bits, one pair | Relabel only | Full chain |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| FPGA routing | CaDiCaL | 0 | 0 | 0 | 0 | 3 |
| FPGA routing | Kissat | 0 | 0 | 0 | 3 | 3 |
| Pigeonhole | CaDiCaL | 0 | 0 | 0 | 0 | 3 |
| Pigeonhole | Kissat | 0 | 0 | 0 | 0 | 3 |
| Relativized pigeonhole | CaDiCaL | 0 | 0 | 0 | 0 | 3 |
| Relativized pigeonhole | Kissat | 0 | 0 | 0 | 0 | 0 |

All 72 rewrite attempts applied. The comparison produced 18 verified
answers, 69 solve timeouts and three checker timeouts. Kissat reported
UNSAT on all three relativized chain runs. Each DRAT replay hit the
120-second checker limit. On FPGA routing even remapping the input alone
was enough for Kissat to finish. That control preserves the input clauses
under renaming and uses the same generation work as the full chain,
including deletion of the ordering clauses before handoff.

| Full chain | CaDiCaL solve s | LRAT check s | Kissat solve s | DRAT check s |
| --- | ---: | ---: | ---: | ---: |
| FPGA routing | 0.072 | 0.034 | 0.034 | 1.527 |
| Pigeonhole | 0.177 | 0.162 | 0.168 | 38.535 |
| Relativized pigeonhole | 1.186 | 1.307 | 1.152 | timed out |

Medians include startup, rewriting, backend search and proof assembly in
the solve column. Checking follows. The [0.5 Hall frontend](../atlas05/README.md)
already handles the first two families faster. For those inputs the new
proof is an alternative. The [single-bit 0.6 detector](../atlas06/README.md)
can choose a different pair from the new group, so the single-pair columns
do not isolate bit count alone.

## Why the first bit matters

In [nine additional trials](first.json) we kept the same full proof
prefix and removed all ordering clauses involving continuation variables.
This leaves just the first-bit comparison between consecutive blocks.
With CaDiCaL, FPGA routing and pigeonhole both timed out three times.
Relativized pigeonhole solved three times with **49 retained binary
clauses**, even without later bits. This is a sufficiency result. It
does not establish minimality, and the diagnostic still paid the full
proof construction cost.

The [role check](roles.py) matched the entire [5,705-clause multiset](roles.json)
including polarities under the detected block alignment. The formula has
the structure of the [relativized pigeonhole principle](https://massimolauria.net/documents/largenarrowproofs.pdf#page=8).
For j from 1 to 50 write Rⱼ for an activity flag, Pᵤⱼ for a choice of
location j by u, and Qⱼₕ for a color h at j.

| Constraints | Clauses |
| --- | ---: |
| Each of five choices has at least one location | 5 |
| Distinct choices cannot occupy the same location | 500 |
| A choice at j implies Rⱼ | 250 |
| Rⱼ implies at least one of four colors | 50 |
| Two active locations cannot share a color | 4,900 |

The first signed bit of each block is **¬Rⱼ**. Ordering these bits puts
active locations first. If R₅ is false, all later locations are inactive,
so five choices must fit into four locations. If R₅ is true, the first
five locations are active and require distinct colors from a set of four.
This gives a two-case explanation of the contradiction. The benchmark
did not instrument which decision CDCL actually made first.

## Certificate accounting

| Family | k × r | Exchanges | Clause images T | Prefix additions | Joined additions |
| --- | ---: | ---: | ---: | ---: | ---: |
| FPGA routing | 11 × 10 | 55 | 10,560 | 46,045 | 46,277 |
| Pigeonhole | 16 × 15 | 120 | 77,640 | 242,170 | 242,466 |
| Relativized pigeonhole | 50 × 10 | 1,225 | 520,625 | 1,654,295 | 1,654,649 |

The large chain rewrites 500 variables and 5,705 clauses into a header
with 90,179 variables and 7,077 clauses. Most extension variables have
already been deleted from the live clauses. The full seed-0 proof takes
112,602,931 bytes. The deterministic prefix plus a saved 58,299-byte
[suffix](relativized-pigeon-hole.suffix.lrat) reproduces it byte for byte.
The [FPGA](fpga-routing.suffix.lrat) and [pigeonhole](pigeon-hole.suffix.lrat)
files are also suffixes. The archived jobs record digests of the original
compressed files. The repository stores just the suffixes. All three
reconstructed proofs were checked against the original inputs.

## Reproduction

The runs used GCC 11.5.0, CaDiCaL 3.1.0, Kissat 4.0.4, seeds 0–2,
10 seconds for solving including a 5-second rewrite cap, and 120 seconds
for the checker. The 128-logical-CPU Linux server was idle before launch.
At most 12 jobs ran concurrently at low priority, each in its own
1,800,000,000-byte cgroup with swap disabled. Peak recorded cgroup memory
was 337.2 MiB. The [job order](trials.py) was shuffled deterministically.
The follow-up used up to six workers. These are development results with
a longer rewrite cap than in 0.6. Both rewrites and the group search
remain opt-in.

Build from the repository root with the pinned sources. The replay
command fetches only the three required public CNFs, verifies their
checksums, regenerates the LRAT prefixes, verifies the full hashes,
then invokes `lrat-check`. The export directory must be new.

```sh
python -m np.native_sat.build --fetch --dependencies-only
python -m np.native_sat.rewrite.build
python -m np.benchmarks.atlas07.replay --fetch --export atlas07-proofs
python -m np.benchmarks.atlas07.roles
python -m unittest np.benchmarks.atlas07.test_evidence
```

For the full set of trials build Kissat and fetch the retired set. Use
the Linux [bounded worker function](../atlas06/README.md#reproduction)
in a clean work cache. These commands run serially.

```sh
python3 -m np.benchmarks.blind25.build --fetch
python3 -m np.benchmarks.atlas06.cases
python3 -m np.benchmarks.atlas07.census > new-census.json
mkdir new-runs
for i in $(seq 0 89); do bounded python3 -m np.benchmarks.atlas07.trials "$i" new-runs || exit 1; done
python3 -m np.benchmarks.atlas07.trials collect new-runs > new-results.json
for i in $(seq 0 8); do bounded python3 -m np.benchmarks.atlas07.first "$i" || exit 1; done
python3 -m np.benchmarks.atlas07.first collect > new-first.json
```
