"""Assign every source record to a work family without inventing equivalences."""
import csv
import json
import re
import sys
from collections import Counter,defaultdict
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.registry import registry,catalog

RANK_FAMILIES={
    'boolean':{1,2,19,20,30,31,32,33,34},
    'linear-and-constraint':{6,35,36,37,38},
    'sets-and-matching':{10,11,12,26,27,28,29,76},
    'numeric-and-packing':{15,16,17,68,69,70,71},
    'routing-and-connectivity':{3,4,5,21,22,23,24,51,52,53,54,55,58,59},
    'graph-structure':set(range(7,10))|{13,14,18,25}|(set(range(39,53))-{51,52})|{56,57,60,61,62,63,64,65,66,67},
    'assignment-and-scheduling':{72,73,74,75,77}|set(range(78,88)),
    'puzzles-and-boards':set(range(88,93)),
    'strings-and-codes':set(range(93,99)),
    'bounded-processes':{99,100},
}
RULES=[
    ('boolean',r'satisfiab|\bsat\b|boolean|horn|autark|circuit'),
    ('linear-and-constraint',r'constraint|\bcsp\b|linear program|integer program|quadratic|polynomial equation'),
    ('assignment-and-scheduling',r'schedul|shop|timetabl|facility|assignment|workforce'),
    ('routing-and-connectivity',r'hamilton|travell?ing|steiner|routing|longest path|longest cycle|disjoint path|spanning|connectiv'),
    ('sets-and-matching',r'set cover|set packing|hitting|exact cover|matching|transversal|hypergraph'),
    ('numeric-and-packing',r'knapsack|subset sum|partition|packing|bin pack|numerical|multiprocessor'),
    ('strings-and-codes',r'string|sequence|superstring|supersequence|codeword|decoding|code distance|alignment'),
    ('puzzles-and-boards',r'puzzle|sudoku|nonogram|minesweeper|tiling|latin square|chess|board'),
    ('geometry',r'geometr|euclidean|polygon|rectangle|circle|sphere|triangul|embedding'),
    ('graph-structure',r'graph|color|clique|dominat|vertex|edge|cut|planar|tree|digraph|isomorph|chromatic'),
    ('bounded-processes',r'planning|petri|reachab|automata|grammar|logic|derivation|game'),
]


def key(value):return re.sub('[^a-z0-9]','',value.casefold())


def main():
    data=registry();queue=catalog();ranked={r['id']:r for r in queue}
    implemented=set(data['frontier'].get('implemented_problem_ids',[r['id'] for r in queue[:data['frontier']['implemented_k']]]))
    aliases=defaultdict(list)
    for r in queue:aliases[key(r['id'])].append(r['id'])
    with (ROOT/'catalog.csv').open(encoding='utf-8',newline='') as stream:source=list(csv.DictReader(stream))
    rows=[]
    for row in source:
        rank=int(row['rank']) if row['rank'] else None
        if rank:
            family=next(name for name,ranks in RANK_FAMILIES.items() if rank in ranks)
            basis='explicit ranked-family assignment'
        elif row['collection']=='Curated standard problems' and row['family'] in RANK_FAMILIES:
            family=row['family'];basis='explicit curated work-family assignment; no alias equivalence inferred'
        else:
            text=(row['name']+' '+row['family']).replace('-',' ')
            family=next((name for name,pattern in RULES if re.search(pattern,text,re.I)),'unclassified')
            basis='keyword work grouping; exact mathematical family still requires review'
        candidates=aliases.get(key(row['name']),[])
        state='implemented_canonical_relation' if rank and row['id'] in implemented else 'alias_candidate_unverified' if candidates and not rank else 'variant_and_implementation_pending'
        rows.append(dict(record_id=row['record_id'],name=row['name'],family=family,grouping_basis=basis,
                         rank=rank,canonical_problem_id=row['id'] if rank else None,
                         candidate_aliases=candidates if not rank else [],status=state,
                         source_url=row['source_url'],source_locator=row['locator'],
                         alias_equivalence_proved=False if not rank else None,
                         parameter_and_witness_audit='executable' if state=='implemented_canonical_relation' else 'pending'))
    if len(rows)!=len(source) or len({r['record_id'] for r in rows})!=len(source):raise AssertionError('inventory must preserve every source record')
    counts=Counter(r['family'] for r in rows);states=Counter(r['status'] for r in rows)
    report=dict(schema_version=1,source_records=len(rows),implemented_canonical_relations=len(implemented),
                counts_by_family=dict(counts),counts_by_status=dict(states),records=rows,
                policy='Work grouping is not a complexity classification or an alias proof. Every source record remains visible. No record is completed merely by resembling an implemented name.')
    (ROOT/'family_inventory.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    lines=['# Family-organized implementation program','',
           f'The implementation program covers all **{len(rows)} source records**. Implementation order follows mathematical families and reusable kernels, independently of the stable impact ranking. A record is not marked implemented from a name match alone. [Machine-readable ledger](family_inventory.json).','',
           '| Work family | Source records | Executable canonical records |','|---|---:|---:|']
    for family,n in sorted(counts.items()):lines.append(f"| {family} | {n} | {sum(r['family']==family and r['status']=='implemented_canonical_relation' for r in rows)} |")
    lines += ['', '## Code layout','',
              '- `families/`: precise models and deterministic native solvers, named by mathematical family.',
              '- `transforms/`: direct constructions grouped by their target/domain techniques; no rank numbers in canonical module names.',
              '- `encodings/`: shared functional CNF backends and independently evaluated size programs.',
              '- `fixtures/`: portable small instances, independently enumerated expected counts, roles, boundary categories and provenance.',
              '- `testing/`: fixture codecs and mandatory positive/strict counting audits.',
              '- Older rank-named modules retain import compatibility only; new implementations go in the family modules. Stable reduction IDs remain valid.',
              '', '## Admission and completion','',
              'Every primitive needs a positive source-count fixture. Every genuinely count-changing implementation needs a separate strict example with more target witnesses, and an exact comparison on the same source instance. Raw-coloring comparisons explicitly name the normalized target instead of calling it the same raw relation.',
              '', 'A family expansion needs exact parameter maps, native solver/oracle agreement, malformed-input and boundary tests, count fibers, and a technique-transfer entry. Sparse composed routes can close a selected family set; the contiguous ranked prefix is reported separately.',
              '', 'The broader census includes aliases, optimization formulations, promise restrictions, and unresolved classification questions. A justified alias or out-of-scope classification requires recorded evidence; keyword grouping does not satisfy that obligation.',
              '', 'The [Boolean wave](BOOLEAN_FAMILY.md), [linear/quadratic/CSP wave](CONSTRAINT_FAMILY.md), and [list/precoloring and graph-map wave](GRAPH_MAPS.md) are implemented. The general direction-tagged map relations and undirected-only restrictions have separate evidence obligations. The [set/matching wave](SET_MATCHING.md) and exact-cover kernel migration are also implemented. The [graph-deletion wave](GRAPH_DELETION.md) is implemented with raw bounded-subset counts and graph-only functional row elimination. The [clique-partition](CLIQUE_PARTITIONS.md) and [long-walk](LONG_WALKS.md) wave adds ranks 49, 51 and 52. Ranks 48 and 50 remain separate gates, so selected-family size and ranked prefix differ. Next: edge clique cover, bicliques and further primary-source alias audits. Solver quality and literature-optimality audits remain separate from executable coverage.']
    (ROOT/'FAMILIES.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    print(json.dumps(dict(source_records=len(rows),statuses=states,families=counts),indent=2))


if __name__=='__main__':main()
