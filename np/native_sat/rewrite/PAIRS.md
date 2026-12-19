# Certified sorting of overlapping pairs

In a graph, swapping vertices i and j moves the variables for their
incident edges. Two such swaps can move the same variable. To keep
the comparisons transitive, fix vertex 0 and use only earlier vertices
as coordinates. The conditional swap still acts on **every** affected
variable. This extends [fixed block sorting](CHAIN.md).

## Invariant and proof

Number the n labels from 0. For i from 1 through p ≤ n−2, compare i
with each j > i. The key K(i,j) reads the signed entries (a,j) for
0 ≤ a < i in order. With two directed entries per pair, append (j,a)
immediately after (a,j). Truncate every key to a common cap if supplied.

For example, at i = 2 a comparison of 2 and 4 uses [02,12] and
[04,14]. An undirected swap also exchanges 23 and 43. The earlier
bound 01 ≤ 02 can become 01 ≤ 04, already proved in pass 1.
The edge 24 is absent from both comparison keys. A tournament swap
negates that edge and a directed swap exchanges 24 and 42.

* Earlier labels stay fixed. A permutation of the tail therefore just
  permutes its keys, including their projections onto any earlier width.
* After each whole pass i, K(i,i) ≤ K(i,j) for every j > i.
  To move the previous minimum bound through a comparison, the compiler
  multiplexes the two already proved bounds at the **old width**.
  The left endpoint of that bound touches only fixed labels. The
  minimum and transitivity steps within a pass use the new width.
* Retain the adjacent comparison for each i < p and all comparisons
  for i = p. Truncation preserves lexicographic order, so these imply
  every omitted bound. Ties are allowed. A satisfying assignment can
  be permuted to meet the bounds. Its orbit may have several survivors.

[StabilizerPrefix.lean](../../formal/NPFormal/StabilizerPrefix.lean)
proves key equivariance, earlier-bound transport, existence of a
satisfying ordered representative under the required exchanges, and
equivalence of the retained and full bounds for constant cell width.
The C++ recognizer, compiler and checker remain outside this Lean proof.
[Tests](../../tests/test_native_pairs.py) reconstruct the group action,
replay LRAT hints and compare projected satisfying sets exhaustively
on small inputs. Symmetry breaking preserves satisfiability and can
change the number of models.

## Exact prefix costs

For each pass i let m = n−1−i, w = min(cap, ai), v = min(cap, a(i−1)).
The arity a is 1 for undirected and tournament pairs and 2 for directed
pairs. The number z of moved Boolean variables in an exchange is
2(n−2), 2(n−2)+1 or 4(n−2)+2 respectively. Let T be the sum of
touched input clauses over the m exchanges, counting a clause once per
exchange. There are d = m−1 minimum decreases, e = d + max(0,m−2)
transitivity steps and b = m prior comparisons to transport if i > 1,
otherwise b = 0.

```text
additions in pass i = 2T + m(4z + 16w − 11) + d(9w − 7) + b(10v − 8) + e(6w − 5)
fresh in pass i     = m(z + 2w − 1) + (d + e)(w − 1) + b(v − 1)
total exchanges     = p(n − 1) − p(p + 1)/2
extra retained CNF  = sum over 1 ≤ i < p of (3w_i − 2) + (n − 1 − p)(3w_p − 2)
```

These counts apply to this compiler, before backend solving. Prefix
deletions are excluded. The [planner](lex.hpp) admits whole passes up
to 120,000 touches and 450,000 additions and checks its predictions
against actual emission. The matched `pairs-relabel` control emits
the same transformations and drops every ordering clause.

## Running the experiment

After [building the dependencies](../README.md), from the repository root run

```sh
python -m np.native_sat.rewrite.build
python -m np.native_sat.rewrite.run file.cnf --mode pairs --screen-ms 5000 --emit-ms 5000 --seconds 60
python -m unittest np.tests.test_native_pairs
```

`--passes` and `--width` bound completed passes and bits per key.
Zero uses the planner limits. [Discovery](pairs.hpp) proposes signed
matrices on 4–64 labels from incident clause stars, directed row and
column families, or triangles sharing an edge. It is incomplete.
Every touched clause image must exist in the original set. The flat
index uses linear probing with a 64-bit fingerprint and exact comparison
of sorted literals before returning an original ID. The compiler snapshots
both payloads before moving any wire, including a single shared sign
flip for tournaments. Completed rewrites use CaDiCaL with LRAT.
A rejected or interrupted proposal falls back to the original input.

`adaptive` also tries pairs after smaller block searches fail. Above
1.2 million literals only the pair search runs on eligible expanded
inputs (up to 500,000 variables, 8 million clauses and 30 million
literals). `auto` keeps its narrower pre-screen. The [retired input
measurements](../../benchmarks/atlas13/PAIRS.md) explain that choice.
