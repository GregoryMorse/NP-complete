"""Generate the deterministic SAT technique index from reviewed source locators."""

import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = """
Normalization|Duplicate-literal removal|E|H21 9.2; K6 preliminary clause conventions|Repeated literals, zero literals rejected|Keep declared universe and raw-size provenance
Normalization|Duplicate-clause removal|E|H21 9.2|Identical units and identical empty clauses|Clause-ID multiplicity is representation, not assignment multiplicity
Normalization|Tautology deletion|E|H21 9.2; K6 preliminary conventions|Opposite literal pair and otherwise unused variables|Do not delete universe variables
Normalization|Forward subsumption|E|H21 9.2.4.1 p397|Equal clauses, empty subsumer, unit subsumer|Map clause implication through gadget predicates
Normalization|Backward subsumption|E|H21 9.2.4.2 p398|Insert empty clause, duplicate clause IDs|Keep valid reason references when clauses disappear
Normalization|Self-subsuming resolution|E|H21 9.2.4.3 p399|Unit resolvent, tautological pivot, repeated pivot|Pull back the strengthened constraint and its reason
Propagation|Unit propagation|B|H21 9.2.1 p394; K6 pp31-39|Empty clause, opposite units, unused variables|Record forced assignments and exact reconstruction
Propagation|Failed-literal probing|E|H21 9.2.2 p395|Probe both polarities, immediate contradiction|Transfer conditional infeasibility, not a guessed branch
Propagation|Necessary assignments from both branches|E|H21 5.4.1.1 p203|Both branches imply same literal; one branch UNSAT|Compute intersection of conditional consequences
Propagation|Double look-ahead|E|H21 5.4.3 pp205-207|Nested assumptions and rollback at each depth|Preserve the full assumption context in explanations
Propagation|Local learning during look-ahead|E|H21 5.4.1 p202|Learned clause already present or becomes unit|Explain every inferred constraint over interface variables
Propagation|Constraint resolvents|E|H21 5.4.1.2 p203|Repeated outputs and contradictory implications|Track how the resolvent translates through a gadget
Propagation|Binary resolution closure|E|H21 9.3.3 p405|All four binary clauses on two variables|Native implication closure with checked reasons
Propagation|Hyper-binary resolution|E|H21 9.3.3 pp405-406|Binary-only input, duplicate implication tails|Pull back learned binaries to compact source constraints
Propagation|Asymmetric literal elimination|E|H21 9.3.4 pp407-408|Empty shortened clause and failed temporary assumption|Do not confuse strengthening with arbitrary literal deletion
Propagation|Clause vivification|E|H21 9.3.4 pp407-408|Clause becomes unit, contradictory prefix, tautology|Replay temporary propagation under a guarded trail
Implication graphs|Strongly-connected-component equivalences|B|H21 9.3.2 pp403-405|Literal and negation in same SCC|Store signed representative equations and reconstruct uniquely
Implication graphs|SCC contradiction detection|E|H21 9.3.2 pp403-405|Single self-loop versus complementary-literal cycle|A contradiction must imply zero models in both domains
Implication graphs|Binary failed-literal reachability|E|H21 9.3.2 p405|No binary clauses; ternary-only failure missed|Keep reachability scope distinct from complete logical implication
Implication graphs|Transitive reduction of binary implications|E|H21 9.3.4 pp407-408|Cycle, alternate path uses removed edge|Retain path certificates after every removal
Implication graphs|Stamping-based implication reasoning|S|H21 9.3.4 pp407-408|Disconnected SCCs and repeated DFS roots|An implementation accelerator still needs sound inference checks
Implication graphs|Separate binary implication arrays|S|H21 5.5.1 p208; K6 Algorithm L|Empty adjacency, duplicate binary clauses|Compile target adjacency operations to source interfaces
Elimination|Bounded variable elimination|D|H21 9.3.1 pp401-403|Pure variable, zero resolvents, tautological resolvents|General fibers are nonuniform; use count-aware elimination or block
Elimination|Gate-aware variable elimination|B|H21 9.3.1 p403 and 9.6.2|Absent output definition, cyclic gate claims|Require a functional definition with unique reconstructed output
Elimination|Semantic elimination with BDDs or truth tables|D|H21 9.3.1 p403|Projected free variable and constant false table|Existential abstraction loses extension multiplicities
Elimination|Bounded variable addition|D|H21 9.3.1 p403|Factorization with two auxiliary extensions|Ordinary BVA is not assumed parsimonious
Elimination|Full-definition variable addition|B|K6 encodings pp97-105; local R04|Unused gate output; repeated gate inputs|Use iff definitions and a topological unique-extension map
Elimination|Blocked clause elimination|D|H21 9.4 pp409-411|Pure blocking literal and empty clause|SAT reconstruction need not enumerate every original model
Elimination|Asymmetric blocked clause elimination|D|H21 9.4 pp409-411|Asymmetric closure changes after rollback|Audit the exact published variant before implementation
Elimination|Covered clause elimination|D|H21 9.4 pp409-411|No resolution candidates and overlapping cover literals|Track witness multiplicities rather than only repaired solutions
Elimination|Reverse-unit-propagation clause addition|E|H21 Ch15 pp635-668|Added clause is empty or already implied|Implied clauses preserve the full model set
Elimination|RAT/blocked clause addition|D|H21 7.8 pp312-316; Ch15|Redundant but nonentailed clause|Proof redundancy is not equality of model sets
Autarkies|Pure-literal autarkies|D|H21 14.11.1 p607; 9.2.3 p396|Clause x or y has three models; fixing x loses one|Search pruning requires explicit counting reconstruction
Autarkies|Autarky detection by look-ahead|D|H21 5.4.2.2 p204|No touched clauses and all touched clauses satisfied|Do not identify weak and ordinary autarkies
Autarkies|Look-ahead autarky resolvents|D|H21 5.4.2.3 p205; 14.13.2 pp625-626|Satisfiability-preserving clause can remove models and is local to a residual node|Do not classify these as ordinary entailed conflict clauses
Autarkies|General autarky reduction|D|H21 14.8.2-14.8.3 pp587-590|Empty assignment, isolated variable, touched unsatisfied clause|Pull back touched-constraint satisfaction, retain all solution branches
Autarkies|Lean-kernel computation|D|H21 14.8.3 p589; 14.10.3 p600|Already lean input; all clauses removed|The unique lean kernel does not encode original model counts
Autarkies|SAT-based autarky search|S|H21 14.10.4 p601|Trivial all-unassigned encoding solution|Use a declared nontriviality condition and verify the autarky
Autarkies|Matching autarkies|D|H21 14.11.2 p608|Hall deficiency, empty clauses, isolated variables|Trace the clause-variable matching into gadget boundary constraints
Autarkies|Linear autarkies|D|H21 14.11.3 pp609-612|Zero coefficients, sign conventions, rational arithmetic|Preserve the defining linear certificate across interfaces
Autarkies|Balanced autarkies|D|H21 14.11.4 p612|Degenerate zero contribution and empty support|Check the precise balancing relation and its count effects
Autarkies|Generalized unit propagation with autarkies|D|H21 14.10.7 p603|Nested search and conditional autarky context|Separate entailed inference from count-changing pruning
Structure|Connected-component decomposition|C|H21 9.2.5 p400; Ch25|Empty component and unused declared variables|Counts multiply only for genuinely independent witness components
Structure|XOR extraction|E|H21 9.6.1 pp414-416|Missing parity clause, duplicate variables cancel|Verify extracted equation against the whole local truth table
Structure|Gaussian elimination on parity constraints|B|H21 9.6.1 pp414-416|Rank zero, inconsistent row, dependent rows|Carry free dimensions and a reversible basis transformation
Structure|Circuit gate recognition|E|H21 9.6.2 pp416-418|Partial gate definition and aliases with complements|Recognized gates need a verified local relation
Structure|Structural hashing|B|H21 9.6.2 pp416-418|Equal versus complemented subcircuits|Merge only equivalent outputs and record aliases
Structure|BDD sweeping|B|H21 9.6.2 pp416-418|Constant outputs and variable ordering changes|Trace equivalence certificates before merging variables
Structure|SAT sweeping|B|H21 9.6.2 pp416-418|Resource cutoff is unknown, not equivalence|Demand a proved equivalence before substitution
Structure|Stalmarck-style reasoning|E|H21 9.6.2 pp416-418|Temporary assumptions and recursive depth bound|Transfer explained relations, not unsupported gate guesses
Structure|Recursive learning|E|H21 9.6.2 pp416-418|Branch-dependent learned information|Guard every consequence by the correct assumptions
Structure|Cone-of-influence reduction|D|H21 Ch27 pp1047-1080|Unused primary inputs and disconnected defined gates|Dropping free inputs changes counts; defined outputs may be reconstructible
Structure|Renamable-Horn detection and subsolving|S|H21 Ch3; Ch14 special classes|Empty formula, inconsistent renaming constraints|Polynomial decision solvability does not imply polynomial model counting
CDCL|Implication graph and reason trail|S|H21 4.3.1 pp140-145|Root-level conflict and reasons deleted while referenced|Represent native propagator reasons in a common constraint language
CDCL|First-UIP conflict analysis|E|H21 4.3.1.1.2 p143|Conflict at level zero and repeated resolution pivot|Pull back the entailed asserting constraint
CDCL|Nonchronological backjumping|S|H21 4.3.1.1.3 p143|Backjump to level zero and unit learned clause|Preserve counting coverage when skipping search regions
CDCL|Recursive learned-clause minimization|E|H21 4.3.1.1.4 p144|Reason cycles and decision literals without reasons|Retain a valid derivation of each deletion
CDCL|Conflict-driven activity branching|S|H21 4.3.1.4 p149|Equal scores, rescaling overflow, no unassigned variables|Use stable tie-breaking; branching score transfer is an experiment
CDCL|Phase saving|S|H21 4.3.1.2.3 p148|New variables, reset, assumptions changing|Ordering only; do not treat a saved phase as forced
CDCL|Deterministic restart schedules|S|H21 4.3.1.2 pp146-148|Restart before any decision and completeness guarantees|Fixed schedule plus progress condition; no PRNG needed
CDCL|Learned-clause database reduction|S|H21 4.3.1.3 p148|Locked reasons and unit/binary learned clauses|Delete search aids without invalidating live explanations
CDCL|Two-watched literals|S|H21 4.3.1.5 pp149-151; K6 Algorithm B|Empty/unit/binary clauses and stale watch after rollback|Map event triggers, not only logical clauses
CDCL|Blocking-literal watch optimization|S|H21 4.3.1.5 pp149-151|Cached blocker becomes unassigned or false|The shortcut must preserve watch invariants
CDCL|Inprocessing at deterministic checkpoints|S|H21 Ch9 introduction and reconstruction|Changing formula under a live trail|Count-aware reconstruction and proof logs must remain valid
CDCL|Incremental solving under assumptions|S|H21 4.4.1.2 p153|Opposite assumptions and repeated solver calls|Guard temporary constraints and preserve base-instance semantics
CDCL|Unsatisfiable core extraction|P|H21 4.4.1.3 p154|Empty core and assumptions already UNSAT|A core is a reason artifact, not a counted witness
Look-ahead|Clause-reduction branching score|S|H21 5.3.1.1 p193|No clause reduction in either polarity|Compare the same residual model sets across gadgets
Look-ahead|Weighted-binary branching score|S|H21 5.3.1.2 p193|Only unit clauses or no binary clauses|Account for gadget-induced artificial binaries
Look-ahead|Backbone-search branching score|S|H21 5.3.1.3 p193|All variables forced versus no backbone|A score is not proof that a variable is globally forced
Look-ahead|Product and complementary branch measures|S|H21 5.3.2 pp195-198; Ch8|One branch closes and both branch measures zero|Keep source and target cost units explicit
Look-ahead|Deterministic candidate preselection|S|H21 5.3.3 pp199-201|Empty candidate set and tied ranks|Record selection overhead and stable ordering
Look-ahead|Tree-based look-ahead|S|H21 5.5.3 p209; K6 Algorithm L|Shared implication prefixes and rollback|Reuse conditional closure with exact assumption signatures
Look-ahead|Eager ternary implication tables|S|K6 Algorithm L pp36-45|A ternary becomes binary after assignment|Trace table events through defined prefix variables
Look-ahead|Chronological DPLL with disjoint branching|C|H21 3.5 p112; K6 Algorithms A/B/D|No clauses, empty clause, last free variable|Disjoint full-witness branches sum exactly
Counting|Free-variable accounting|C|H21 25.2.1 pp997-1001|Entire universe free and only maximum-ID variable used|Multiply by 2 to free-variable count; never infer universe from occurrences
Counting|Component caching|C|H21 25.2.1 pp997-1001|Same clauses with different boundary assignments|Cache keys include witness universe and boundary conditions
Counting|Deterministic decomposition and counting DPLL|C|H21 25.2.1 pp997-1001|Disconnected clauses and isolated variables|Multiply independent components and sum disjoint branches
Counting|Knowledge compilation to d-DNNF|C|H21 25.2.2 pp1001-1003|Nondeterministic OR and overlapping AND variables|Determinism and decomposability are counting obligations
Counting|BDD exact counting|C|H21 Ch3 and 25.2.2|Skipped levels and declared unused variables|Account for gaps in the decision-variable order
Counting|Exact model enumeration with blocking clauses|C|H21 4.4.3.4 p159|Empty model and partial versus full model|Block exactly one intended witness or a specified projection class
Counting|Counting-safe preprocessing reconstruction|B|H21 Ch9 and Ch25; local counting audit|Nonuniform fibers from pure literals or BVE|A one-model reconstruction stack is insufficient for #SAT
Encoding|Full Tseitin equivalences|B|H21 Ch2; K6 pp97-105|Repeated input, constant gate, unused output|Keep deterministic gate evaluation as the witness encoder
Encoding|Polarity-aware Plaisted-Greenbaum encoding|D|H21 Ch2 and 9.6.2|Auxiliary output never forced in one direction|Projected correctness is not ordinary parsimony
Encoding|Pairwise cardinality encoding|B|H21 Ch28; local R23|At-most-zero, exactly-one empty domain|No auxiliaries means straightforward assignment correspondence
Encoding|Sequential counters and totalizers|D|H21 Ch28 pp1087-1125|Bound outside 0..n and unforced auxiliary states|Audit every auxiliary fiber; strengthen definitions if necessary
Encoding|Sorting/cardinality networks|D|H21 Ch28 pp1087-1125|Padding constants and equal input wires|Only full functional gate encodings guarantee unique gate values
Encoding|Binary adder PB encodings|B|H21 Ch28 pp1087-1125|Overflow, negative coefficients, zero weight|Use exact arithmetic and uniquely defined carry variables
Encoding|Symmetry breaking|D|H21 Ch13 pp509-570; K6 pp105-113|Nontrivial stabilizers and already anchored instances|Orbit counts differ from raw counts; do not assume a uniform factor
Proofs|Resolution proof checking|P|H21 Ch7 and Ch15|Tautological resolvent, missing premise, empty conclusion|Check translated proof steps independently
Proofs|RUP/DRAT/LRAT-style proof logging|P|H21 Ch15 pp635-668|Deleted clause IDs and extension variables|A decision proof is not a count certificate
Proofs|Native propagator explanations / lazy clauses|P|P15 lazy clause generation; H21 Ch4|Conditional reasons and incomplete cut detection|Preserve entailedness under the gadget witness map
"""

EFFECTS = {
    "E": "same full model set when implemented under its stated entailment preconditions",
    "B": "bijection/count preservation requires explicit reconstruction or full functional definitions",
    "D": "decision-preserving or orbit/projected technique; not ordinary-count-safe by default",
    "S": "search/data-structure mechanism; completeness and counting coverage remain separate obligations",
    "C": "exact counting architecture with stated disjointness/independence conditions",
    "P": "proof/explanation/certificate mechanism, not a witness-counting transformation",
}


def main() -> None:
    rows = []
    for i, line in enumerate(DATA.strip().splitlines(), 1):
        family, name, effect, locator, boundary, transfer = line.split("|")
        rows.append(dict(id=f"sat-tech:{i:03}", family=family, name=name,
                         deterministic="yes_with_fixed_ties_and_schedules", counting_effect=effect,
                         source_locator=locator, boundary_obligations=boundary,
                         transfer_obligation=transfer, implementation_status="inventory_not_implemented"))
    (ROOT / "sat_techniques.json").write_text(json.dumps({"source_key": "H21=local full 2021 Handbook; K6=local Knuth Fascicle 6; P15=PAPERS.md", "effect_key": EFFECTS, "techniques": rows}, indent=2) + "\n", encoding="utf-8")
    with (ROOT / "sat_techniques.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    lines = ["# Deterministic SAT technique inventory", "",
             f"**{len(rows)} named techniques/mechanisms**, sourced chiefly to the user's full 2021 handbook and Knuth's Fascicle 6. This is an index and implementation/review backlog, not {len(rows)} implemented optimizations.", "",
             "See [LOCAL_SOURCES.md](LOCAL_SOURCES.md) for verified files and page conventions, [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md) for gadget tracing, and [COUNTING.md](COUNTING.md) for count safety.", "",
             "[JSON](sat_techniques.json) · [CSV](sat_techniques.csv)", "", "## Counting-effect key", ""]
    for code, meaning in EFFECTS.items():
        lines.append(f"- **{code}**: {meaning}.")
    lines += ["", "Random walks, randomized restarts, sampling, survey propagation, and approximate counters remain separately indexed in the source books; they are outside this deterministic implementation priority. Fixed-seed randomized tests are test-data generation, not a randomized solver.", ""]
    for family in dict.fromkeys(r["family"] for r in rows):
        lines += ["## " + family, "", "| ID | Technique | Effect | Source locator | Boundary / transfer obligation |", "|---|---|---|---|---|"]
        for row in rows:
            if row["family"] == family:
                lines.append(f"| `{row['id']}` | {row['name']} | {row['counting_effect']} | {row['source_locator']} | {row['boundary_obligations']}; {row['transfer_obligation']} |")
        lines.append("")
    (ROOT / "SAT_TECHNIQUES.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(json.dumps({"techniques": len(rows), "by_effect": dict(Counter(r['counting_effect'] for r in rows))}, indent=2))


if __name__ == "__main__":
    main()
