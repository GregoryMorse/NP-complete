# Primary reviews and construction candidates

This directory holds source-level distinctions and candidates that have not passed the executable admission gates. It does not increase the selected problem count. The checked production snapshot is recorded in [STATUS](../STATUS.md); research scripts in `np/tmp` are intentionally excluded from that full-suite evidence and carry their own hashes.

- [Source reviews](source_reviews.json): twelve primary-source reviews covering witness semantics, input bounds, decisionization and possible aliases. No counting alias is admitted just by this review.
- [Edge clique cover](clique_cover_review.md): primary ESA 2023 lead, exact compatibility-graph sizes and a counted counterexample to an unqualified partition bijection.
- [Tight cuts to bipartite edge subsets](tight_cut_bipartite.md): conditional exact construction with a free-port connector, complete formulas and inverse argument. [Finite evidence](connected_cut_prototype.json): all 150 tiny graph/bound inputs pass. This remains an unadmitted candidate.
- [CSPLib clique example](clique_source_example.json): attributed five-vertex example with independent counts separating exactly-k, at-least-k, maximum and maximal cliques. Reproduce using `python np/tmp/audit_clique_source.py`.

Candidate adoption requires a frozen witness relation, source adapters, native solver/oracle, positive and boundary fixtures, exact size programs, inverse/count tests and registry evidence. A finite exhaustive check supports an implementation; the general construction argument supplies the mathematical claim.
