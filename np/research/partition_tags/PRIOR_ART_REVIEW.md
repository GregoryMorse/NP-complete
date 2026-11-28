# Forward numeric prior-art check, 2026-11-14

P05, Bartlett's bachelor's thesis v2, section 4.9.2 (printed pages 77-78;
PDF pages 76-77), fixes the last Partition item selected and adds `T+1` and
`S+1-T`. This normalized two-anchor reference is prior art; raw oriented
counting uses a different convention.
[Primary source](https://arxiv.org/pdf/2506.12255v2).

Independent implementation review: handle infeasible targets separately, retain
indexed identities for equal weights, and pack the actual emitted fields.
Our complementary/reordered first-false layout has `N=n+2` and common field
`bits(max(M,T+1,S+1-T))`. Lean verifies our maps and boundary branches directly.
No source code was copied.

P115 independently records the known single-anchor construction. The fixed
five-item/one-hot frontiers use elementary antichain/binomial arguments;
mathematical or formalization priority remains unestablished. This targeted
review does not establish exhaustive prior-art coverage for those blocks or
for their proposed general compiler. No literature-first claim is admitted.
