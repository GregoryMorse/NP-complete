# Atlas 3.5 on 32 fresh competition instances

**Both frontends verified the same 11 UNSAT instances out of 32.**
All eleven pairs produced byte-identical LRAT proofs. No new rank
projection fired. The [retired graph gains](../atlas41/README.md)
therefore have no measured counterpart in this transfer sample.

## Scored results

| Structural frontend | Verified UNSAT | Verified SAT | Returned unknown | Timed out | Total solve s | Total check s |
|---|---:|---:|---:|---:|---:|---:|
| 3.4 | 11/20 | 0/12 | 13 | 8 | 7.244 | 4.796 |
| 3.5 | 11/20 | 0/12 | 13 | 8 | 7.257 | 4.775 |

The two arms also agreed on the disposition of each miss. Across the
21 misses, aggregate time was 2.289 s on 3.4 and 2.294 s on 3.5.
Median miss times were 88.40 and 90.18 ms. A single trial per arm
does not establish an overhead difference.

| Label | Verified in each arm | Paths |
|---|---:|---|
| Coloring | 1/2 | colour-hall |
| Coloring-clique | 2/2 | colour-hall |
| Graph isomorphism | 2/2 | support |
| Mutilated chessboard | 2/2 | hall, implied-component |
| Pigeon-hole | 1/2 | hall |
| Register allocation | 2/2 | hall |
| Tseitin formulas | 1/2 | graph |

Both frontends missed all cases of independent-set reconfiguration,
Mycielski coloring, MaxSAT optimum, set covering, Hamiltonian cycle,
subgraph isomorphism, scheduling, school timetabling and Sudoku.
The pool has two instances per label, with equal label weight.
Independent-set reconfiguration is distinct from the static
independent-set decision encoding. There were no remaining main-track
static independent-set instances under these exclusions.

## Completion audit

Each arm made two successful support grants for graph isomorphism
and one unsuccessful proof grant on `5f686105`. Both versions ran
out of time writing the Tseitin proof at the 1 s deadline. The 11
scored proofs totaled 49,120,425 bytes per arm and passed lrat-check.

In a [separate post-score diagnostic](diagnostic42.json) only the
proof window was increased to 12 s with a 15 s outer cap. Both runs
returned identical verified graph-parity proofs of 9,740,740 additions
and 701,872,667 bytes. Version 3.4 took 2.062 s to solve and 9.56 s
to check. Version 3.5 took 2.027 s and 9.59 s. This isolates a
completion deadline loss. Neither score includes the rerun.
The scored runs used the original 1 s default. A [later controller
update](../atlas43/README.md) raised it to 5 s.

## Reproduction

[The protocol](PLAN.md), [selection](selection.json), runner and
binary pins were committed in `0d71b76` before formula retrieval.
The 2020 through 2024 sample excludes 2025 and 2026 main-track
identifiers and 641 earlier raw input digests. Family labels recur.
The [input lock](inputs42.json) gives original GBD identifiers,
isohashes and compressed and uncompressed SHA-256 digests.
The [paired archive](results42.json) retains all 64 trials, including
unsolved paths and proof hashes. This comparison used the 3.5
frontend at `eb4883f`. It predates the 3.5.1 sparse proposal.

On Linux, build the frontends and checker as in
[study 39](../atlas39/README.md), verify the hashes in
[study 41](../atlas41/run.py) and run the [paired script](run.py)
from a clean output directory. With both result files and the
original binaries, `python -B -m np.benchmarks.atlas42.diagnostic`
repeats the separate [timing control](diagnostic.py).
Run `python -B -m unittest np.benchmarks.atlas42.test_panel` for
offline metadata, exclusion, score and proof digest checks.
This experiment measures the structural frontends without a CDCL backend.
It cannot estimate a full solver's competition score.
