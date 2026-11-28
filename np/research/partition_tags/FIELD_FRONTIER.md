# Item and field frontiers for three free bits

This written proof and independent codec replay extend the isolated
payload minima. The new frontier awaits Lean integration. It concerns
positive indexed Partition and a common positive unsigned width $b$.
The dimensions are item count $N$, width $b$, and payload $Nb$.

| Contract | Undominated vectors $(N,b,Nb)$ |
|---|---|
| Decision only | $(0,1,0)$ |
| Normalized exact | $(7,2,14)$ |
| Raw exact | $(5,2,10)$ |
| Normalized strict division | $(8,2,16)$ and $(30,1,30)$ |
| Raw strict division | $(7,2,14)$ and $(14,1,14)$ |
| Normalized positive uniform, factor one allowed | $(7,2,14)$ and $(30,1,30)$ |
| Raw positive uniform, factor one allowed | $(5,2,10)$ and $(14,1,14)$ |

The strict two-bit points use factor two and the existing explicit codecs.
The strict one-bit points use unit weights and different factors given
below. Each one-bit point reduces the common width at the cost of more
items. The normalization fixes the first target bit false and leaves one
empty witness. [Payload proof and existing attaining codecs](PAYLOAD_PROOF.md).

## Size exclusions with arbitrary positive weights

In any solution of a nonempty raw instance the selected weight is half
the total. Complementation pairs the raw solutions. An odd total gives
zero. Equal-sum sets of positive weights form an antichain and a family
of such sets on \(t\) items has size at most \(\binom{t}{\lfloor t/2\rfloor}\).
One proof counts permutations whose initial segments contain a family
member. Each permutation contributes at most one event, and an \(r\)-set
contributes \(r!(t-r)!\) events. For \(t=4,5\) the resulting bounds are
six and ten. Removing the first fixed bit gives the previous \(N\ge6\)
when there are at least eight normalized witnesses. The corresponding
raw lower bound is \(N\ge5\).

With six items, a balanced singleton permits only itself and its
complement. If there is a balanced pair of weights \(a,b\), the four
remaining items have total \(a+b\). The possibilities selecting both
anchors or neither contribute exactly two. A selection using one
anchor needs a subset of the remainder of weight \(b\) or \(a\);
the two counts agree by complementation. The four-item antichain bound
gives at most \(2+2\cdot6=14\) raw witnesses. Otherwise every solution
selects three items. If two weights differ, triples containing exactly
one of this pair form six swap pairs. At most one triple in each pair
can be balanced. The other eight triples use both or neither of the
distinguished items. Raw count is again at most 14. If all weights
agree the raw count is 20. Thus no six-item instance has 16 raw
witnesses or any higher positive multiple of eight. Normalized exact
and raw strict division both require \(N\ge7\).

With seven items, the singleton and pair arguments give at most two
and 22 raw witnesses respectively. If those cases are absent, half
the raw solutions are triples and half are complements of triples.
Balanced triples are pairwise intersecting, because disjoint balanced
triples would leave an unselected positive weight. The Erdős–Ko–Rado
bound gives at most \(\binom62=15\) triples on seven labels. To see
this finite case directly, fix a cyclic ordering and one accepted
interval of length three starting at zero. The other accepted interval
starts belong to \(\{1,2,5,6\}\), with at most one from each disjoint
pair \((1,5),(2,6)\). At most three intervals per ordering qualify.
Over all \(7!\) linear orderings considered cyclically, each fixed
triple contributes \(7\cdot3!\cdot4!\) interval occurrences. Double
counting yields 15. Hence there are at most 30 raw witnesses with
seven items, below the 32 required by normalized strict division.
The six-item bound above also excludes that contract, so \(N\ge8\).
[Erdős, Ko and Rado, theorem 1](https://www.renyi.hu/~p_erdos/1961-07.pdf) ·
[Katona's circle proof](https://real.mtak.hu/21117/1/paper_20.pdf)

## Unit widths and attainment

At width one every positive weight is one. For nonzero even \(N\), raw
count is \(\binom N{N/2}\) and normalized count is
\(\binom{N-1}{N/2}\). Counts for even sizes increase: embed a smaller
balanced subset by selecting exactly one designated item from each
additional pair. At \(N=6\) the counts 20 and 10 already exceed eight.
The smaller lengths permitted by each exact dimension bound do not
give eight. Thus neither exact contract can use width one.

The first positive raw strict multiple of eight among unit instances
occurs at \(N=14\), with 3,432 witnesses and factor 429. The first
normalized strict multiple occurs at \(N=30\), with 77,558,760 witnesses
and factor 9,694,845. The replay checks every smaller unit length against
independent Pascal recurrence counts. The witness maps rank a
fixed-cardinality Boolean word by the number of completions in its
preceding false branch. Unranking follows the reverse choice and
subtracts that same count on a true branch. Induction on remaining
positions using Pascal's identity proves both inverse laws, including
zero and full counts. The mixed index is the three source bits plus
eight times the tag. Source and tag are recovered by remainder and
quotient by eight. In the normalized codec the first target bit is
fixed and the remaining 29 bits select 15 ones.

For widths at least two, the attained minimum dimensions above dominate
all larger dimensions and all larger widths. For width one, the first
attaining lengths dominate every later length in the same contract.
These comparisons prove the stated Pareto frontiers. They also show
why the 14-item raw strict point belongs alongside the smaller
seven-item point when field capacity is a separate cost.

Run `python np/research/partition_tags/frontier_check.py`. The replay
checks the finite interval incidence argument, small positive weight
profiles, unit-count thresholds and the actual rank/unrank witnesses.
The 30-item codec is sampled across the rank ranges. Its inverse laws
follow from the induction above. [Evidence](frontier_check.json).
