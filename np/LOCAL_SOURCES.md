# Verified local references

All five files below were opened successfully. Titles, page counts, and SHA-256 hashes refer to the actual bytes. SAT texts were inspected selectively; the five-page Rubin paper was read and its relevant diagrams inspected. This is not a blanket independent proof audit of the books. Full-text extractions and page renders remain in ignored `np/tmp/pdfs/`; source PDFs are not copied into the exported study.

| Key | Verified file | PDF pages | SHA-256 |
|---|---|---:|---|
| H21 | [Full Handbook of Satisfiability, second edition](<C:/Users/Gregory/Downloads/Handbook of Satisfiability (2n - Biere, Armin & Heule, Marjin &_6907.pdf>) | 1486 | `9f96245a12f4f0c504d42fa8c8ae875a17f88ae01bfd022e13d481702414f1d3` |
| PRE21 | [Biere–Järvisalo–Kiesl preprocessing manuscript](<C:/Users/Gregory/Downloads/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf>) | 46 | `72dc941bb7788b8bc422e6380690d60cf8a582493d90f4907174cd9592cb48a0` |
| K6 | [Knuth, Volume 4 Fascicle 6, Satisfiability](<C:/Users/Gregory/Downloads/Donald E. Knuth - The Art of Computer Programming, Volume 4, Fascicle 6_ Satisfiability-Addison-Wesley Professional (2015).pdf>) | 320 | `5a2cd54a56bb18ed56961da69604a7b4ddef6f4519ac7573b30d287929138773` |
| K4B | [Knuth, Volume 4B, Combinatorial Algorithms Part 2](<C:/Users/Gregory/Downloads/Donald Knuth - The Art of Computer Programming_ Volume 4B_ Combinatorial Algorithms Part 2. 4B-Addison-Wesley Professional (2022).pdf>) | 734 | `49bc454ec9b6a3a46360e33eae2c2a826e4e02426b70a8d0629cc79466438dd9` |
| R74 | [Rubin, A Search Procedure for Hamilton Paths and Circuits](<C:/Users/Gregory/Downloads/321850.321854.pdf>) | 5 | `6fb31a6cb933a44be0869f516873c4a13d8dacb8751134055f452e8ccffc4434` |

The user supplied the full handbook path during this pass, resolving the earlier missing-file search. The bounded filename/metadata search is no longer needed. K4B is a later consolidated reference, not an additional independent source for counting the same technique twice.

Rubin's publisher URL still returns 403, but the local five-page copy resolves the source-access gap. PDF pages 1-5 correspond to printed pp576-580: §3 universal vertex at p576; deduction rules p577; F7/F8 at pp578-579; F9 and component diagrams at p579; canonical forms and composition at p580. [Audit and implementation mapping](RUBIN_AUDIT.md).

## Handbook reading spine

The verified edition is edited by Armin Biere, Marijn Heule, Hans van Maaren, and Toby Walsh, FAIA volume 336, DOI [10.3233/FAIA336](https://doi.org/10.3233/FAIA336). File-name misspellings are not used as author metadata. Locators in our technique table are **printed page numbers**; in this PDF the inspected main-text pages have a +20 PDF-page offset, e.g. printed p588 is PDF page608. Check section headings when using another edition.

| Topic | Printed locator | Purpose |
|---|---|---|
| CNF encodings | Ch2, pp75–100 | Definitions, polarity, propagation, auxiliary witnesses. |
| Complete algorithms | Ch3, pp101–132 | Elimination, inference, DPLL, hybrid search. |
| CDCL | Ch4, pp133–182 | Reasons, first UIP, backjumping, minimization, deterministic schedules/data structures. |
| Look-ahead | Ch5, pp183–212 | Branch measures, local learning, necessary assignments, double look-ahead, autarkies. |
| Proof complexity | Ch7, pp233–350 | Proof systems, limitations of inference, extended resolution. |
| Branching heuristics | Ch8, pp351–390 | Measures and tree-size reasoning; fixed tie rules for determinism. |
| Preprocessing | Ch9, pp391–435 | Matches PRE21's chapter identity; manuscript page numbers differ. |
| Symmetry | Ch13, pp509–570 | Orbits, stabilizers, symmetry breaking; raw-count implications. |
| Minimal unsatisfiability/autarkies | Ch14, pp571–633 | General autarkies, lean kernels, matching/linear/balanced systems, safe assignments. |
| Proofs of unsatisfiability | Ch15, pp635–668 | Independent correctness artifacts for decision solving. |
| Exact model counting | Ch25, pp993–1014 | Counting DPLL, caching/decomposition, compilation. |
| Approximate counting | Ch26, pp1015–1046 | Separate randomized/weighted track, not default implementation priority. |
| Non-clausal SAT/circuits | Ch27, pp1047–1086 | Structure-aware reasoning and ATPG. |
| PB/cardinality | Ch28, pp1087–1130 | Arithmetic propagation, encodings, exact bounds. |

Autarky locators inspected particularly closely: §14.8.2 pp587–589 (definition), §14.8.3 p589 (lean kernel), §14.10 pp598–605 (finding/using), §14.11 pp605–616 (restricted systems), §14.13.2 pp625–626 (look-ahead autarky clauses). The latter preserves satisfiability and is local to a residual node; it must not be confused with arbitrary globally entailed learned clauses.

## Knuth reading spine

Fascicle 6 contains §7.2.2.2. Printed page numbers differ from the full 4B volume; use the algorithm IDs as stable locators:

| Locator | Focus |
|---|---|
| Algorithm 7.2.2.2A, pp28–29 | Backtracking baseline. |
| Algorithm 7.2.2.2B, p31 | Watching. |
| Algorithm 7.2.2.2D, pp33–34 | Unit-aware DPLL organization. |
| Algorithm 7.2.2.2L, pp38–39 and surrounding pp36–45 | Look-ahead, binary/ternary structures, implications. |
| Algorithm 7.2.2.2I, p61 | Clause-learning formulation. |
| Algorithm 7.2.2.2C, p68 | CDCL organization. |
| pp95–97 | Preprocessing entry point. |
| pp97–105 | Encodings and forcing. |
| pp105–113 | Symmetry and satisfiability-preserving maps. |
| pp113–124 | “One hundred test cases” as a benchmark-discovery section; exact examples need individual locators before adoption. |

Algorithms P/W and the stochastic/message-passing material remain source references, while deterministic complete reasoning is the current priority. Exercises and detailed answers are not reproduced. Specific adopted examples should carry exercise IDs and independently generated small instances.
