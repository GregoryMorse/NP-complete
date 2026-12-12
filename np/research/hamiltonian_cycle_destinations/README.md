# Hamiltonian cycle compositions to TSP and longest cycle

The registered directed source routes share H02. It uses three vertices per
source vertex, two internal edges per copy, and one crossing for each
directed arc. On a directed source with `n ≥ 2` and `m` arcs the common
undirected graph has `N = 3n` vertices and `E = 2n+m` edges. Smaller
inputs give the empty graph. The three following compositions preserve
the original count exactly in the ordinary canonical witness conventions.
[Typed composition and size proofs](SplitCycleDestinations.lean)

| Route | Destination fields |
|---|---|
| `C03-dhc-tsp` | `N` vertices, `P = N(N-1)/2` pairs, one bit per weight, zero budget in one bit, payload `P+1` |
| `CREF-metric-dhc-tsp` | `N` vertices, `P` pairs, two bits per weight, budget `N` in `b = max(1,bit_length(N))` bits, payload `2P+b` |
| `C10-directed-hamiltonian-cycle-longest-cycle` | Same `(N,E)` graph, threshold `N` in vertices |

Both TSP suffixes use the exact tight-budget cost proof. The cycle
continuation preserves the vertex word because its length is at least the
order and at most the order. The variable-length relation roots a tour at
the least visited label and normalizes reversal. At full length, covering
all vertices makes that least label zero. Orders below three have no
canonical undirected cycle under either relation. This also proves the
direct graph-preserving `LW01-longest-cycle` primitive.
[Spanning and boundary proof](SpanningLongestCycle.lean)

## Size bounds

The alternatives use one uniform simple undirected template per directed
source vertex and the same out-to-in crossing rule. The prefix preserves
feasibility on all directed inputs. The existing two-port exclusion
forces at least three vertices per template, and a nonport-neighbor
argument forces at least two internal edges. H02 attains both bounds.
For longest cycle, retaining the graph and using its order as threshold
carries those bounds through all three destination fields.
For orders at least four, Lean also forces the spanning threshold among
order-only choices on unchanged undirected graphs. A cycle on all but
one vertex with the remaining vertex isolated defeats every lower
threshold. A spanning ring defeats every higher threshold.
[Threshold proof](CycleThresholdMinimum.lean)

For TSP the alternatives retain those split vertices in a complete
unsigned format with positive declared field widths. The bounds cover
vertices, pairs, both widths and integer payload. The metric comparison
additionally requires a nominal positive bad cost of at least two that
fits the weight field, and a budget at least the target order. Decision
correctness suffices for the split lower bounds. The constructors attain
these bounds with exact counts. Wider layouts, different graph
representations and instance-dependent templates are outside the comparison.

## Replay

Run `python -B -m np.research.hamiltonian_cycle_destinations.verify` from the
repository root. The audit checks the Lean declarations from source and
compares the registered Python outputs with the Lean targets. The Python
replay enumerates complete source and target witness sets on its small
inputs and checks both directions of every codec.
[Verification receipt](../../results/hamiltonian-cycle-destinations-lean.json)
