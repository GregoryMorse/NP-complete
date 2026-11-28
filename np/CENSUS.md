# Bounded census of established NP and counting problems

Scope agreed 2026-10-27: make a serious, finite attempt to collect established named problems and published variants. The task is a bibliographic census, not an enumeration of arbitrary languages. Collection continues independently of the selected implementation/counting square. Both [catalog.csv](catalog.csv) and [PROBLEMS.md](PROBLEMS.md) contain all 900 source records; [ranked_catalog.csv](ranked_catalog.csv) is the stable 100-entry implementation queue. [PARAMETERS.md](PARAMETERS.md) supplies encoding profiles for every ranked entry.

## What was actually compiled

[NP_INVENTORY.md](NP_INVENTORY.md) and [inventory.csv](inventory.csv) now contain **900 source records**: the original 899 from six bounded collections plus one reviewed standard problem added on 2026-10-31. The additions are maintained in [curated_inventory.json](curated_inventory.json), so regeneration preserves them.

| Collection | Coverage in this pass | Evidence limit |
|---|---:|---|
| Existing rank v1 | All 100 rows | The implementation order is unchanged. |
| Crescenzi–Kann optimization compendium | **All 229 distinct problem pages linked from its index** | Historical optimization definitions; audit each threshold relation, numeric encoding, and current result. |
| Liverpool annotated NP list | All entries **1–88** | Introductory “Wombat Eating Assignment” example 0 explicitly excluded; historical teaching source. |
| CSPLib | All **98** numerical-index tasks | Benchmark families are not blanket NP-completeness claims. |
| Contributed Garey–Johnson extraction | All **342** problem-name/reference rows | **Secondary discovery only**; includes historical open problems and stronger complexity classes. |
| Demaine–Gasarch–Hajiaghayi draft | **42** selected named variants with section/page locators | Pinned 2026-02-16 draft; not a census of the entire book or final edition. |
| Curated standard problems | **1 established NP-complete decision problem** | [Unary-time-bounded nondeterministic acceptance](BOUNDED_ACCEPTANCE.md), with primary sources, parameters and written classification; its self-padded encoding is not counted separately. |

The 864 normalized-name groups in the summary are **not 864 different mathematical problems**. Synonyms, optimization/decision counterparts, and restrictions overlap. The source namespaces deliberately preserve disagreements instead of falsely merging different witness relations. A future semantic crosswalk must state when two names denote the same decision relation, a restriction, an optimization counterpart, or merely a shared family.

[COUNTING_INVENTORY.md](COUNTING_INVENTORY.md) contains **144 explicit counting/adjacent task records**: 40 source-backed hard families requiring precise reduction/variant audits, 88 finite polynomial-verifier counts with no hardness assertion, 8 tractable controls, and 8 adjacent tasks that must not be silently classified as ordinary #P. Membership-only rows are useful associated counts, not a claim that each has a separately published counting-hardness theorem.

## Finite search protocol and stopping rule

1. Cover every row/page in the four named accessible indexes above and preserve reference codes, original source URLs, access date, hashes, and review status.
2. Check the historical book route, a modern author-hosted lower-bound reference, and primary counting dichotomy/reliability/order/orientation sources.
3. Add named variants from the modern reference where the exact section locator is available; do not create an unlimited Cartesian product of every parameter restriction.
4. Separate discovery from classification. Never mark a row NP-complete merely because its optimization version is hard, because it appears in an NP-themed book, or because a contributor says so.
5. Reviewed additions outside these indexes use the curated supplement with a stable ID, source, exact variant and classification status.
6. Stop this pass when the fixed accessible indexes are fully accounted for, counting families and exclusions are explicit, regeneration works, and verification passes. Further source families go into a finite gap ledger rather than an unbounded search loop.

This pass has completed those accessible-index obligations. It is a much broader census than the original ranked 100, but **does not establish that every published named problem has been found**.

## Primary source and quality policy

- [Crescenzi–Kann](https://www.csc.kth.se/tcs/compendium/): editors' own catalog. It says its results were last updated in 2000; old “open” references and approximation bounds need current proof checks.
- [Liverpool](https://cgi.csc.liv.ac.uk/~ped/teachadmin/COMP202/annotated_np.html): instructor's annotated catalog with Garey–Johnson codes. It provides an independent discovery/cross-reference route.
- [CSPLib](https://www.csplib.org/Problems/): maintainers' structured problem index. Fixed-size puzzles, optimization models, and families with nontrivial certificate encodings stay flagged.
- [Garey–Johnson extraction issue](https://github.com/CodingThrust/problem-reductions/issues/183): retained only as a **contributed discovery artifact**, not relied on for technical classification or reduction correctness. The original academic-hosted PDF timed out over HTTPS and HTTP; the original-book audit is still open.
- [Modern reference](https://hardness.mit.edu/): author-hosted draft accessed; the final publication is a different version. The draft covers NP, #P, PSPACE, geometry, games, and other classes, so only explicitly selected rows are imported and membership warnings remain.
- [Counting sources](COUNTING.md): primary papers and the user-provided SAT handbook anchor counting taxonomy. Weighted/complex/projected tasks are separated.

Only compact factual names, codes, and locators are exported. Raw pages, PDFs, and local full-text extractions are in ignored caches. No whole textbook prose, exercises, or answer keys are redistributed in the inventory.

## Explicit unresolved coverage gaps

| Gap | Concrete next audit |
|---|---|
| Garey–Johnson original Appendix A | Verify each contributed code/title against the original book; identify starred non-NP entries and historical open problems. Do not count the extraction as an independently verified 342-problem NP list. |
| Semantic alias crosswalk | Link source rows to stable domain IDs without merging different graph directions, threshold/count relations, or witness quotients. |
| Johnson's subsequent columns | Survey the finite bibliography of his NP-completeness columns; no claim that all column results are imported yet. |
| Modern domain surveys | Graph restrictions, geometric representation, computational biology, coding, elections, learning, and cryptographic decision languages need dedicated source audits. |
| #P completeness reduction type | Record parsimonious, factor, metric, and Turing hardness separately for every adopted theorem. |
| Finite constraint-language families | Represent a language-parametrized theorem schema, then enumerate established named instances; do not invent infinitely many “new” rows for arbitrary parameter choices. |
| Post-2000 classification changes | Replace historical status only with a primary theorem locator; “open in 1979” does not mean open now. |
| Closed-form reduction and solver technique coverage | Collection does not imply that reductions/solvers exist here. The hard parsimony gate stays in effect. |

## Reproducibility

`python np/tools/build_inventory.py`, `python np/tools/build_counting_catalog.py`, and `python np/tools/build_techniques.py` regenerate the compact exported catalogs. The first requires the ignored source cache; the latter two use the explicit curated records in their scripts. `collect_sources.py` reads a fixed source list plus the finite same-directory compendium index; it does not recursively crawl the web.

[inventory_summary.json](inventory_summary.json) records source retrieval hashes and failed URLs. Its `semantic_unique_problem_count` is deliberately null until variant-level reconciliation has been done. These catalogs do not reorder rank v1 or authorize any square expansion.
