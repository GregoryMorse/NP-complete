# Deterministic SAT technique inventory

**91 named techniques/mechanisms**, sourced chiefly to the user's full 2021 handbook and Knuth's Fascicle 6. This is an index and implementation/review backlog, not 91 implemented optimizations.

See [LOCAL_SOURCES.md](LOCAL_SOURCES.md) for verified files and page conventions, [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md) for gadget tracing, and [COUNTING.md](COUNTING.md) for count safety.

[JSON](sat_techniques.json) · [CSV](sat_techniques.csv)

The [decision solver coverage table](COMPETITIVE_SAT.md#technique-coverage) tracks the techniques available through CaDiCaL and the repo's arithmetic pass.

## Counting-effect key

- **E**: same full model set when implemented under its stated entailment preconditions.
- **B**: bijection/count preservation requires explicit reconstruction or full functional definitions.
- **D**: decision-preserving or orbit/projected technique; not ordinary-count-safe by default.
- **S**: search/data-structure mechanism; completeness and counting coverage remain separate obligations.
- **C**: exact counting architecture with stated disjointness/independence conditions.
- **P**: proof/explanation/certificate mechanism, not a witness-counting transformation.

Random walks, randomized restarts, sampling, survey propagation, and approximate counters remain separately indexed in the source books; they are outside this deterministic implementation priority. Fixed-seed randomized tests are test-data generation, not a randomized solver.

## Normalization

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:001` | Duplicate-literal removal | E | H21 9.2; K6 preliminary clause conventions | Repeated literals, zero literals rejected; Keep declared universe and raw-size provenance |
| `sat-tech:002` | Duplicate-clause removal | E | H21 9.2 | Identical units and identical empty clauses; Clause-ID multiplicity is representation, not assignment multiplicity |
| `sat-tech:003` | Tautology deletion | E | H21 9.2; K6 preliminary conventions | Opposite literal pair and otherwise unused variables; Do not delete universe variables |
| `sat-tech:004` | Forward subsumption | E | H21 9.2.4.1 p397 | Equal clauses, empty subsumer, unit subsumer; Map clause implication through gadget predicates |
| `sat-tech:005` | Backward subsumption | E | H21 9.2.4.2 p398 | Insert empty clause, duplicate clause IDs; Keep valid reason references when clauses disappear |
| `sat-tech:006` | Self-subsuming resolution | E | H21 9.2.4.3 p399 | Unit resolvent, tautological pivot, repeated pivot; Pull back the strengthened constraint and its reason |

## Propagation

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:007` | Unit propagation | B | H21 9.2.1 p394; K6 pp31-39 | Empty clause, opposite units, unused variables; Record forced assignments and exact reconstruction |
| `sat-tech:008` | Failed-literal probing | E | H21 9.2.2 p395 | Probe both polarities, immediate contradiction; Transfer conditional infeasibility, not a guessed branch |
| `sat-tech:009` | Necessary assignments from both branches | E | H21 5.4.1.1 p203 | Both branches imply same literal; one branch UNSAT; Compute intersection of conditional consequences |
| `sat-tech:010` | Double look-ahead | E | H21 5.4.3 pp205-207 | Nested assumptions and rollback at each depth; Preserve the full assumption context in explanations |
| `sat-tech:011` | Local learning during look-ahead | E | H21 5.4.1 p202 | Learned clause already present or becomes unit; Explain every inferred constraint over interface variables |
| `sat-tech:012` | Constraint resolvents | E | H21 5.4.1.2 p203 | Repeated outputs and contradictory implications; Track how the resolvent translates through a gadget |
| `sat-tech:013` | Binary resolution closure | E | H21 9.3.3 p405 | All four binary clauses on two variables; Native implication closure with checked reasons |
| `sat-tech:014` | Hyper-binary resolution | E | H21 9.3.3 pp405-406 | Binary-only input, duplicate implication tails; Pull back learned binaries to compact source constraints |
| `sat-tech:015` | Asymmetric literal elimination | E | H21 9.3.4 pp407-408 | Empty shortened clause and failed temporary assumption; Do not confuse strengthening with arbitrary literal deletion |
| `sat-tech:016` | Clause vivification | E | H21 9.3.4 pp407-408 | Clause becomes unit, contradictory prefix, tautology; Replay temporary propagation under a guarded trail |

## Implication graphs

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:017` | Strongly-connected-component equivalences | B | H21 9.3.2 pp403-405 | Literal and negation in same SCC; Store signed representative equations and reconstruct uniquely |
| `sat-tech:018` | SCC contradiction detection | E | H21 9.3.2 pp403-405 | Single self-loop versus complementary-literal cycle; A contradiction must imply zero models in both domains |
| `sat-tech:019` | Binary failed-literal reachability | E | H21 9.3.2 p405 | No binary clauses; ternary-only failure missed; Keep reachability scope distinct from complete logical implication |
| `sat-tech:020` | Transitive reduction of binary implications | E | H21 9.3.4 pp407-408 | Cycle, alternate path uses removed edge; Retain path certificates after every removal |
| `sat-tech:021` | Stamping-based implication reasoning | S | H21 9.3.4 pp407-408 | Disconnected SCCs and repeated DFS roots; An implementation accelerator still needs sound inference checks |
| `sat-tech:022` | Separate binary implication arrays | S | H21 5.5.1 p208; K6 Algorithm L | Empty adjacency, duplicate binary clauses; Compile target adjacency operations to source interfaces |

## Elimination

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:023` | Bounded variable elimination | D | H21 9.3.1 pp401-403 | Pure variable, zero resolvents, tautological resolvents; General fibers are nonuniform; use count-aware elimination or block |
| `sat-tech:024` | Gate-aware variable elimination | B | H21 9.3.1 p403 and 9.6.2 | Absent output definition, cyclic gate claims; Require a functional definition with unique reconstructed output |
| `sat-tech:025` | Semantic elimination with BDDs or truth tables | D | H21 9.3.1 p403 | Projected free variable and constant false table; Existential abstraction loses extension multiplicities |
| `sat-tech:026` | Bounded variable addition | D | H21 9.3.1 p403 | Factorization with two auxiliary extensions; Ordinary BVA is not assumed parsimonious |
| `sat-tech:027` | Full-definition variable addition | B | K6 encodings pp97-105; local R04 | Unused gate output; repeated gate inputs; Use iff definitions and a topological unique-extension map |
| `sat-tech:028` | Blocked clause elimination | D | H21 9.4 pp409-411 | Pure blocking literal and empty clause; SAT reconstruction need not enumerate every original model |
| `sat-tech:029` | Asymmetric blocked clause elimination | D | H21 9.4 pp409-411 | Asymmetric closure changes after rollback; Audit the exact published variant before implementation |
| `sat-tech:030` | Covered clause elimination | D | H21 9.4 pp409-411 | No resolution candidates and overlapping cover literals; Track witness multiplicities rather than only repaired solutions |
| `sat-tech:031` | Reverse-unit-propagation clause addition | E | H21 Ch15 pp635-668 | Added clause is empty or already implied; Implied clauses preserve the full model set |
| `sat-tech:032` | RAT/blocked clause addition | D | H21 7.8 pp312-316; Ch15 | Redundant but nonentailed clause; Proof redundancy is not equality of model sets |

## Autarkies

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:033` | Pure-literal autarkies | D | H21 14.11.1 p607; 9.2.3 p396 | Clause x or y has three models; fixing x loses one; Search pruning requires explicit counting reconstruction |
| `sat-tech:034` | Autarky detection by look-ahead | D | H21 5.4.2.2 p204 | No touched clauses and all touched clauses satisfied; Do not identify weak and ordinary autarkies |
| `sat-tech:035` | Look-ahead autarky resolvents | D | H21 5.4.2.3 p205; 14.13.2 pp625-626 | Satisfiability-preserving clause can remove models and is local to a residual node; Do not classify these as ordinary entailed conflict clauses |
| `sat-tech:036` | General autarky reduction | D | H21 14.8.2-14.8.3 pp587-590 | Empty assignment, isolated variable, touched unsatisfied clause; Pull back touched-constraint satisfaction, retain all solution branches |
| `sat-tech:037` | Lean-kernel computation | D | H21 14.8.3 p589; 14.10.3 p600 | Already lean input; all clauses removed; The unique lean kernel does not encode original model counts |
| `sat-tech:038` | SAT-based autarky search | S | H21 14.10.4 p601 | Trivial all-unassigned encoding solution; Use a declared nontriviality condition and verify the autarky |
| `sat-tech:039` | Matching autarkies | D | H21 14.11.2 p608 | Hall deficiency, empty clauses, isolated variables; Trace the clause-variable matching into gadget boundary constraints |
| `sat-tech:040` | Linear autarkies | D | H21 14.11.3 pp609-612 | Zero coefficients, sign conventions, rational arithmetic; Preserve the defining linear certificate across interfaces |
| `sat-tech:041` | Balanced autarkies | D | H21 14.11.4 p612 | Degenerate zero contribution and empty support; Check the precise balancing relation and its count effects |
| `sat-tech:042` | Generalized unit propagation with autarkies | D | H21 14.10.7 p603 | Nested search and conditional autarky context; Separate entailed inference from count-changing pruning |

## Structure

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:043` | Connected-component decomposition | C | H21 9.2.5 p400; Ch25 | Empty component and unused declared variables; Counts multiply only for genuinely independent witness components |
| `sat-tech:044` | XOR extraction | E | H21 9.6.1 pp414-416 | Missing parity clause, duplicate variables cancel; Verify extracted equation against the whole local truth table |
| `sat-tech:045` | Gaussian elimination on parity constraints | B | H21 9.6.1 pp414-416 | Rank zero, inconsistent row, dependent rows; Carry free dimensions and a reversible basis transformation |
| `sat-tech:046` | Circuit gate recognition | E | H21 9.6.2 pp416-418 | Partial gate definition and aliases with complements; Recognized gates need a verified local relation |
| `sat-tech:047` | Structural hashing | B | H21 9.6.2 pp416-418 | Equal versus complemented subcircuits; Merge only equivalent outputs and record aliases |
| `sat-tech:048` | BDD sweeping | B | H21 9.6.2 pp416-418 | Constant outputs and variable ordering changes; Trace equivalence certificates before merging variables |
| `sat-tech:049` | SAT sweeping | B | H21 9.6.2 pp416-418 | Resource cutoff is unknown, not equivalence; Demand a proved equivalence before substitution |
| `sat-tech:050` | Stalmarck-style reasoning | E | H21 9.6.2 pp416-418 | Temporary assumptions and recursive depth bound; Transfer explained relations, not unsupported gate guesses |
| `sat-tech:051` | Recursive learning | E | H21 9.6.2 pp416-418 | Branch-dependent learned information; Guard every consequence by the correct assumptions |
| `sat-tech:052` | Cone-of-influence reduction | D | H21 Ch27 pp1047-1080 | Unused primary inputs and disconnected defined gates; Dropping free inputs changes counts; defined outputs may be reconstructible |
| `sat-tech:053` | Renamable-Horn detection and subsolving | S | H21 Ch3; Ch14 special classes | Empty formula, inconsistent renaming constraints; Polynomial decision solvability does not imply polynomial model counting |

## CDCL

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:054` | Implication graph and reason trail | S | H21 4.3.1 pp140-145 | Root-level conflict and reasons deleted while referenced; Represent native propagator reasons in a common constraint language |
| `sat-tech:055` | First-UIP conflict analysis | E | H21 4.3.1.1.2 p143 | Conflict at level zero and repeated resolution pivot; Pull back the entailed asserting constraint |
| `sat-tech:056` | Nonchronological backjumping | S | H21 4.3.1.1.3 p143 | Backjump to level zero and unit learned clause; Preserve counting coverage when skipping search regions |
| `sat-tech:057` | Recursive learned-clause minimization | E | H21 4.3.1.1.4 p144 | Reason cycles and decision literals without reasons; Retain a valid derivation of each deletion |
| `sat-tech:058` | Conflict-driven activity branching | S | H21 4.3.1.4 p149 | Equal scores, rescaling overflow, no unassigned variables; Use stable tie-breaking; branching score transfer is an experiment |
| `sat-tech:059` | Phase saving | S | H21 4.3.1.2.3 p148 | New variables, reset, assumptions changing; Ordering only; do not treat a saved phase as forced |
| `sat-tech:060` | Deterministic restart schedules | S | H21 4.3.1.2 pp146-148 | Restart before any decision and completeness guarantees; Fixed schedule plus progress condition; no PRNG needed |
| `sat-tech:061` | Learned-clause database reduction | S | H21 4.3.1.3 p148 | Locked reasons and unit/binary learned clauses; Delete search aids without invalidating live explanations |
| `sat-tech:062` | Two-watched literals | S | H21 4.3.1.5 pp149-151; K6 Algorithm B | Empty/unit/binary clauses and stale watch after rollback; Map event triggers, not only logical clauses |
| `sat-tech:063` | Blocking-literal watch optimization | S | H21 4.3.1.5 pp149-151 | Cached blocker becomes unassigned or false; The shortcut must preserve watch invariants |
| `sat-tech:064` | Inprocessing at deterministic checkpoints | S | H21 Ch9 introduction and reconstruction | Changing formula under a live trail; Count-aware reconstruction and proof logs must remain valid |
| `sat-tech:065` | Incremental solving under assumptions | S | H21 4.4.1.2 p153 | Opposite assumptions and repeated solver calls; Guard temporary constraints and preserve base-instance semantics |
| `sat-tech:066` | Unsatisfiable core extraction | P | H21 4.4.1.3 p154 | Empty core and assumptions already UNSAT; A core is a reason artifact, not a counted witness |

## Look-ahead

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:067` | Clause-reduction branching score | S | H21 5.3.1.1 p193 | No clause reduction in either polarity; Compare the same residual model sets across gadgets |
| `sat-tech:068` | Weighted-binary branching score | S | H21 5.3.1.2 p193 | Only unit clauses or no binary clauses; Account for gadget-induced artificial binaries |
| `sat-tech:069` | Backbone-search branching score | S | H21 5.3.1.3 p193 | All variables forced versus no backbone; A score is not proof that a variable is globally forced |
| `sat-tech:070` | Product and complementary branch measures | S | H21 5.3.2 pp195-198; Ch8 | One branch closes and both branch measures zero; Keep source and target cost units explicit |
| `sat-tech:071` | Deterministic candidate preselection | S | H21 5.3.3 pp199-201 | Empty candidate set and tied ranks; Record selection overhead and stable ordering |
| `sat-tech:072` | Tree-based look-ahead | S | H21 5.5.3 p209; K6 Algorithm L | Shared implication prefixes and rollback; Reuse conditional closure with exact assumption signatures |
| `sat-tech:073` | Eager ternary implication tables | S | K6 Algorithm L pp36-45 | A ternary becomes binary after assignment; Trace table events through defined prefix variables |
| `sat-tech:074` | Chronological DPLL with disjoint branching | C | H21 3.5 p112; K6 Algorithms A/B/D | No clauses, empty clause, last free variable; Disjoint full-witness branches sum exactly |

## Counting

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:075` | Free-variable accounting | C | H21 25.2.1 pp997-1001 | Entire universe free and only maximum-ID variable used; Multiply by 2 to free-variable count; never infer universe from occurrences |
| `sat-tech:076` | Component caching | C | H21 25.2.1 pp997-1001 | Same clauses with different boundary assignments; Cache keys include witness universe and boundary conditions |
| `sat-tech:077` | Deterministic decomposition and counting DPLL | C | H21 25.2.1 pp997-1001 | Disconnected clauses and isolated variables; Multiply independent components and sum disjoint branches |
| `sat-tech:078` | Knowledge compilation to d-DNNF | C | H21 25.2.2 pp1001-1003 | Nondeterministic OR and overlapping AND variables; Determinism and decomposability are counting obligations |
| `sat-tech:079` | BDD exact counting | C | H21 Ch3 and 25.2.2 | Skipped levels and declared unused variables; Account for gaps in the decision-variable order |
| `sat-tech:080` | Exact model enumeration with blocking clauses | C | H21 4.4.3.4 p159 | Empty model and partial versus full model; Block exactly one intended witness or a specified projection class |
| `sat-tech:081` | Counting-safe preprocessing reconstruction | B | H21 Ch9 and Ch25; local counting audit | Nonuniform fibers from pure literals or BVE; A one-model reconstruction stack is insufficient for #SAT |

## Encoding

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:082` | Full Tseitin equivalences | B | H21 Ch2; K6 pp97-105 | Repeated input, constant gate, unused output; Keep deterministic gate evaluation as the witness encoder |
| `sat-tech:083` | Polarity-aware Plaisted-Greenbaum encoding | D | H21 Ch2 and 9.6.2 | Auxiliary output never forced in one direction; Projected correctness is not ordinary parsimony |
| `sat-tech:084` | Pairwise cardinality encoding | B | H21 Ch28; local R23 | At-most-zero, exactly-one empty domain; No auxiliaries means straightforward assignment correspondence |
| `sat-tech:085` | Sequential counters and totalizers | D | H21 Ch28 pp1087-1125 | Bound outside 0..n and unforced auxiliary states; Audit every auxiliary fiber; strengthen definitions if necessary |
| `sat-tech:086` | Sorting/cardinality networks | D | H21 Ch28 pp1087-1125 | Padding constants and equal input wires; Only full functional gate encodings guarantee unique gate values |
| `sat-tech:087` | Binary adder PB encodings | B | H21 Ch28 pp1087-1125 | Overflow, negative coefficients, zero weight; Use exact arithmetic and uniquely defined carry variables |
| `sat-tech:088` | Symmetry breaking | D | H21 Ch13 pp509-570; K6 pp105-113 | Nontrivial stabilizers and already anchored instances; Orbit counts differ from raw counts; do not assume a uniform factor |

## Proofs

| ID | Technique | Effect | Source locator | Boundary / transfer obligation |
|---|---|---|---|---|
| `sat-tech:089` | Resolution proof checking | P | H21 Ch7 and Ch15 | Tautological resolvent, missing premise, empty conclusion; Check translated proof steps independently |
| `sat-tech:090` | RUP/DRAT/LRAT-style proof logging | P | H21 Ch15 pp635-668 | Deleted clause IDs and extension variables; A decision proof is not a count certificate |
| `sat-tech:091` | Native propagator explanations / lazy clauses | P | P15 lazy clause generation; H21 Ch4 | Conditional reasons and incomplete cut detection; Preserve entailedness under the gadget witness map |

