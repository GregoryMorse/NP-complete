# Exact Cover to Steiner Tree with a minimum uniform incidence weight

For indexed rows of maximum size $d$ on $u$ elements, assign weight $d$
to each row–element edge. A tree within budget $u(d+1)$ then encodes
**exactly one** cover. This is the least uniform nonnegative integer
weight guaranteeing equal counts for every instance of the same $(u,d)$.
The theorem also allows the competitor to choose its own budget.

For example, 16 private singletons have 32 edges. The earlier uniform
weight $u$ needs a budget of 272 and 169 bits for the edge weights and
budget. The new weight 1 needs a budget of 32 and 38 bits. The decision
rule uses weight 0, budget 16 and 37 bits. All three keep the same graph.

## Comparison class

Keep the incoming bijective route into Exact Cover, the indexed rows, a
root terminal, one terminal per element and a nonterminal per row. Connect
the root to row $i$ at cost $|S_i|$ and row $i$ to each of its elements at
cost $c$. Count every edge subset forming a tree on the terminals and all
selected endpoints. A zero-cost edge to an empty row is optional. Repeated
rows have distinct indices.

The budget $B$ and incidence weight $c$ may be arbitrary nonnegative
integers depending on $(u,d)$. For division, allow $k$ independent tag
states per underlying tree, a promised divisor $q$ and an arbitrary
bijection between tagged trees and covers paired with $q$ labels. Both
$k$ and $q$ depend only on $(u,d)$. This allows a hypothetical improvement
from a native factor with $k=1$. Exact counting specializes to $k=q=1$.
Strict division requires $q>1$.

All variants reject a missing element first, returning two isolated
terminals with no edges, $B=0$ and one bit per numeric field. Checking
the union of the input rows avoids allocating storage proportional to
a possibly enormous binary-encoded $u$. Omitting these inputs from the
comparison leaves the same bounds because every graph in the class
would already be impossible. See [the guard proofs](RankRoutes.lean).

## Closed forms on inputs covering the universe

Let $t$ count rows and $I$ count incidences before any tag. The branch
$u=d=0$ includes arbitrary indexed empty rows.

| Contract | Minimum $c$ | Minimum $B$ | Additional edges $a$ | Decoding |
|---|---:|---:|---:|---|
| Decision, $d≤1$ or $d=u$ | 0 | $u$ | 0 | First full row when $d=u$, otherwise first singleton per element |
| Decision, $1<d<u$ | $d$ | $u(d+1)$ | 0 | Selected root edges |
| Exact | $d$ | $u(d+1)$ | 0 | Selected root edges |
| Strict division | $d$ | $u(d+1)$ | 1 | Strip the first root bit as a tag and divide by two |

For $u=0$ with no rows the decision decoder returns the empty selection.
One independent optional root edge to a fresh empty row realizes the
strict rule. It has a cost in space and serves as a separate strict
benchmark. Prefer exact for ordinary counting. The [single-element
codec](../division.py) can use a smaller native factor construction
by letting the divisor depend on the number of singleton rows.

- $n_v=1+t+u+a$, $m_e=t+I+a$, $r=1+u$. The edge mask has $m_e$ bits.
- With $w(z)=\max(1,\lceil\log_2(z+1)\rceil)$, the least shared edge
  width is $w(d)$ and the least budget width is $w(B)$. The integer
  payload is $m_e w(d)+w(B)$. A largest row forces its root weight
  even on the cheap decision branch. The tag bound concerns binary
  edge choices. No minimum on auxiliary vertices in other layouts is claimed.
- On the supported branch $u≤I$. Building the sorted simple graph takes
  $O((t+I+1)\log(t+I+2))$ comparisons and linear space. This is a
  direct code bound. The Lean proof concerns semantics and sizes.

## Why the bounds meet

Write $J$ for selected incidences, $H$ for selected root edges, $A$ for
active rows and $R$ for the sum of selected root weights. Connectivity
forces $J≥u$ and a tree satisfies $J+H=A+u$. Rows joined to the root
contribute at most their root weight in incidences. Each other active
row contributes at most $d$. For $c≥d$ we therefore have

$$J≤R+c(A-H),\qquad R+cJ≥J+cu.$$

The stated budget forces $J=u$ and $R≤u$. Each element then has degree
one, every active row attaches to the root, and all its incidences are
present. Choosing full stars is the inverse. The argument retains
nonminimal trees with optional empty rows. See [RankBound](RankBound.lean)
and [the decision projections](RankDecision.lean).

For $d>0$, start with one row covering the first $d$ elements and a
singleton for each remaining element. Empty rows may be added. In this
partition each covering tree must buy every incidence and every nonempty
root edge, forcing $B≥u(c+1)$. Counts agree at every sufficient budget,
so $k=q$ on this profile. A nonempty collection of tag choices cannot
compensate for extra trees on a different input of the same profile.

Add a singleton duplicating the first element. Keep all incidences and
all root edges except the one to the large row. This is an extra tree of
cost $u(c+1)+1+c-d$, affordable whenever $c<d$. All cover images still
fit. For decision with $1<d<u$, instead add that element to the first
private singleton outside the large row. Both overlapping rows are
forced in a cover, making the input impossible. The same extra tree
remains affordable. See [the family](RankFamily.lean), [extra
trees](RankOverlap.lean) and [the lower bounds](RankMinimum.lean).

When $u=0$, empty rows again give equal counts and force $k=q$.
Consequently a strict factor needs at least two states on every
profile admitting covers. With $m$ extra binary edge choices,
$k≤2^m$ forces $m≥1$. [RankTag](RankTag.lean) proves the matching
split, rank invariance, edge count and unsigned payload comparison.

## Reproduction and limits

```python
from np.classic import ExactCover
from np.research.steiner.rank.routes import build
from np.reductions import recover_count

p = ExactCover(1, ((0,), (0,)))
r = build(p)                              # two covers and two trees
assert r.decode(r.encode((True, False))) == (True, False)
assert recover_count(build(p, contract="strict_division"), 4) == 2
```

Run `python -m np.research.steiner.rank.verify` from the repository root.
The [receipt](../../../results/steiner-rank-lean.json) audits 73 Lean
declarations, compares 642 numbered graphs and 688 witness round trips,
and checks 294 positive and negative route inventories. The small census
enumerates every edge mask for all 214 multisets of up to three rows on
at most three elements. These give 172 covers, 2,158 decision trees,
172 exact trees and 344 tagged trees. Larger boundary cases use a
graph-only recognizer and cover search. The recognizer is compared with
all masks on the small census. Python correspondence remains finite.

The 49 routes share the final step. The incoming maps, root costs,
topology and tag independence are fixed. Instance-specific penalties,
row-specific weights, different graph constructions and alternative
prefixes remain open. The registered implementation stays unchanged.

[Blumenstock, §16.3](https://openscience.ub.uni-mainz.de/server/api/core/bitstreams/5abb9fe1-a703-4f1e-b4c7-f2aaa99a4c70/content#page=191)
gives the two-overlapping-pairs counterexample to zero incidence costs.
[NTU course notes, p. 5](https://www.csie.ntu.edu.tw/~kmchao/tree19spr/a_note_for_SMT.pdf#page=5)
use $d+1$ and budget $u(d+2)$. The new threshold saves one unit of
weight and $u$ units of budget relative to that construction. Binary
widths can tie. Publication priority of these bounds remains open.
