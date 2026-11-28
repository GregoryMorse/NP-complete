"""Expose every source-record status and all 625 first-25 ordered cells."""
import csv
import json
import sys
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.registry import catalog,registry
from np.routing import route_coverage,count_recovery_coverage,exact_variant_coverage,family_coverage


def main():
    with (ROOT/'catalog.csv').open(encoding='utf-8',newline='') as f:inventory=list(csv.DictReader(f))
    data=registry();queue=catalog();coverage=route_coverage(25);core=data['frontier']['implemented_k']
    implemented=set(data["frontier"].get("implemented_problem_ids",[r["id"] for r in queue[:core]]))
    cells=coverage['cells']
    for cell in cells:
        if cell['status']=='missing' and cell['source']=='sat' and cell['target']=='3-coloring':
            cell.update(status='proved_impossible_under_raw_witness_convention',
                        evidence='formal/NPFormal/ColorObstruction.lean; PARSIMONY_LIMITS.md',
                        reason='SAT can have two models; raw proper three-colorings cannot have exactly two witnesses.')
        cell['lean_scope']=('identity/composition laws proved; individual Python primitives not generally formalized'
                            if cell['status']!='missing' else 'no matching implementation proof')
        if cell['status']=='proved_impossible_under_raw_witness_convention':
            cell['lean_scope']='compiled no_xor_equiv_raw_three theorem; no construction can satisfy this raw witness contract'
        elif {cell['source'],cell['target']}=={'set-cover','hitting-set'}:
            cell['lean_scope']='incidence-transpose witness relation proved in both directions; concrete Python adapter tested separately'
    counts=dict(Counter(c['status'] for c in cells))
    recovery=count_recovery_coverage(25);exact=exact_variant_coverage(25)
    recovery_by={(c['source'],c['target']):c for c in recovery['cells']}
    for cell in cells:cell['count_recovery']=recovery_by[cell['source'],cell['target']]
    report=dict(requested_k=25,ordered_cells=625,active_contiguous_k=core,
                counts=counts,cells=cells,family_raw_square=family_coverage(data=data),family_exact_square=family_coverage(exact=True,data=data),implemented_canonical_relations=len(implemented),ordinary_raw_contiguous_k=12,count_recovery_square=recovery,exact_variant_square=exact,
                scope=f'{len(inventory)} source records are an inventory, not {len(inventory)} implemented or mutually parsimonious relations. No catalog alias is silently promoted.',
                formal_scope='formal/README.md',raw_square_25_ordinary_parsimony_possible=False,
                obstruction='Fixed raw labeled 3-coloring is rank 14. Retaining that relation prevents an ordinary parsimonious full square; anchored variants must have their own IDs.')
    (ROOT/'parsimony_audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    primitives=data['implementations'];rows=[]
    for record in inventory:
        identifier=record['id'] if record.get('rank') else record['record_id']
        outgoing=[r['id'] for r in primitives if r['source']==identifier and r['counting']=='bijective']
        incoming=[r['id'] for r in primitives if r['target']==identifier and r['counting']=='bijective']
        rank=int(record['rank']) if record.get('rank') else None
        status=('active_count_tested_square' if rank and rank<=core else
                'family_count_tested_square' if identifier in implemented else
                'native_and_partial_bijective_edges' if outgoing or incoming else
                'raw_count_obstruction_no_full_square' if identifier=='3-coloring' else
                'cataloged_no_executable_bijection_audited')
        rows.append(dict(record_id=record['record_id'],problem_id=identifier,rank=rank or '',status=status,
                         bijective_outgoing=';'.join(outgoing),bijective_incoming=';'.join(incoming),
                         source_url=record.get('source_url','')))
    with (ROOT/'parsimony_inventory.csv').open('w',encoding='utf-8',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)
    lines=['# Parsimony: implemented coverage and the full inventory','',
           f'Active square: **K={core}**. All 625 raw cells have exact count recovery, and all 625 explicit normalized-variant cells have witness bijections. The ordinary raw prefix remains K=12. [JSON](parsimony_audit.json); [constructions](K25.md).',
           '', f'The independent family selection contains {len(implemented)} canonical relations with complete raw-recovery and normalized-exact closure. See [family program](FAMILIES.md) and [Boolean constructions](BOOLEAN_FAMILY.md).',
           '', f'The [{len(rows)}-record status CSV](parsimony_inventory.csv) covers every source record. A source listing, theorem lead, tested Python bijection and compiled Lean theorem are different evidence levels. The source inventory is not a claim of {len(rows)} implementations.',
           '', '| First-25 status | Cells |','|---|---|']
    lines += [f'| {k} | {v} |' for k,v in counts.items()]
    lines += ['', '## Where the actual parsimonious reductions are','',
              '[reductions.json](reductions.json) records primitive constructors; `counting: bijective` is the explicit parsimony contract. [routes.json](routes.json) records reviewed compositions. [Formula ledger](REDUCTION_FORMULAS.md) and [Lean scope](formal/README.md).',
              '', '| Rank | Problem | Direct bijective outgoing IDs | Direct bijective incoming IDs |', '|---|---|---|---|']
    by_rank={int(r['rank']):r for r in rows if r['rank']}
    for record in queue[:25]:
        row=by_rank[int(record['rank'])]
        lines.append(f"| {record['rank']} | `{record['id']}` | {row['bijective_outgoing'] or 'None implemented'} | {row['bijective_incoming'] or 'None implemented'} |")
    lines += ['', '## Why raw and exact-variant tracks have separate names','',
              'Rank 14 counts labeled proper three-colorings. Any nonempty coloring has two distinct color rotations; an empty vertex set has one coloring. No such graph has exactly two colorings. SAT has a two-model instance, so that ordered reduction is impossible under ordinary parsimony. [Lean proofs](formal/NPFormal/ColorObstruction.lean) check both vertex cases and the explicit XOR-CNF obstruction.',
              'The revised policy permits proved uniform fibers with exact division. SAT to raw coloring has factor six; SAT to separately named normalized coloring has factor one. Raw coloring to SAT remains bijective on all labeled assignments. Compositions multiply proved uniform factors. Assignment-dependent multiplicities do not qualify for recovery.',
              f'All first 25 now have executable relations, deterministic native solvers, exact source-statistic size programs and tested reduction bases. The {len(rows)}-record inventory retains its alias/classification scope. Literature optimality and competitive performance remain separate audits.']
    (ROOT/'PARSIMONY.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    print(json.dumps(dict(inventory_records=len(rows),active_k=core,first25_statuses=counts),indent=2))


if __name__=='__main__':main()
