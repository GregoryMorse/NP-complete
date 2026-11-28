# Edge clique cover: primary lead and counting gate

Review date: 2026-10-28. Rank 48 remains unadmitted. Rank 49 now has a separate executable canonical partition relation, documented in ../CLIQUE_PARTITIONS.md; that implementation does not identify it with raw edge clique cover.

Hevia, Kallus, McClintic, Reisner, Strash and Wilson, [Solving Edge Clique Cover Exactly via Synergistic Data Reduction](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2023.61), ESA 2023, 61:1-61:19, is P88 in the paper ledger. The publisher metadata and [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol274-esa2023/LIPIcs.ESA.2023.61/LIPIcs.ESA.2023.61.pdf) sections 4.2 and 5.1-5.2 were inspected. The paper transforms uncovered edges into vertex-clique-cover vertices while using the original graph to test compatibility. Its lifted reduction rules are a concrete donor for cross-domain preprocessing. The paper optimizes minimum cover size; it does not establish a bijection of every bounded raw cover. The linked [software](https://github.com/darrenstrash/Redu3ECC) has not been reviewed or adopted; the paper's CC BY 4.0 license is not evidence of the code license.

## Locally derived exact statistics

For the full compatibility graph H, one vertex represents each edge of G. Two such vertices are adjacent exactly when their endpoint union is a clique in G. Thus n_H=m_G and m_H=3T+3Q, where T and Q count triangles and four-cliques in G. Incident edge pairs have a unique triangle; disjoint pairs have a unique four-clique and three pairings. The threshold is unchanged. These are our exact accounting deductions from the construction, not a claim that the paper supplies this closed form.

For an uncovered subset E', n_H=|E'| and m_H counts compatible pairs within E', with compatibility still tested in G. Replacing G by its uncovered-edge subgraph can delete required compatibility. The page/section locator and this distinction must remain in an implementation contract.

## Separate witness relations before admitting a bridge

On K3 at k=3, restrict raw families to distinct cliques of size at least two. The four possible cliques are the three edges and the triangle. There are eight unordered families of at most three cliques covering all edges: seven contain the triangle (zero, one or two extra edges), and one consists of all three edges.

The compatibility graph is also K3, but its unordered vertex partitions have count five: one single block, three two-block partitions and one three-block partition. Thus the optimization correspondence cannot be treated as an ordinary count bijection for these raw conventions. The accidental equality at k=2 is insufficient evidence. These locally enumerated cases are a proposed regression fixture, not an admitted reduction.

A polynomial certificate bound also needs an explicit convention when binary k is large. Minimal/irredundant families, bounded distinct families, ordered padded slots, maximal cliques and edge partitions are different counting relations. Preserve them as named variants and require positive/full-fiber tests for whichever is implemented. Do not normalize them silently.
