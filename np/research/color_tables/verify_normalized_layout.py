"""Audit the width bound for the retained normalized-color labels."""

from collections import Counter
import json

from np.families.coloring import Coloring
from np.formulas import predict_parameters
from np.graphs import Graph
from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build

from .verify import HERE, ROOT


RECEIPT = 'results/normalized-color-layout-lean.json'
DECLARATIONS = tuple('NPFormal.NormalizedColorLayout.'+name for name in (
    'capped_colors','root_zero','local_checks','realizes','row_capacity','uniform_width_minimum',
))
INPUTS = ('research/color_tables/verify_normalized_layout.py','encodings/functional.py','families/coloring.py',
          'circuits.py','registry.py','reductions.json','formulas.py','reduction_formulas.json')


def selected(data):
    return [r for r in data['implementations'] if r['function']=='domain_to_cnf' and r['counting']=='bijective'
            and r['source'] in ('normalized-graph-coloring','normalized-3-coloring') and r['target'] in ('sat','3sat')]


def fixtures(kind):
    palettes = (3,) if kind=='normalized-3-coloring' else range(7)
    for k in palettes:
        for n in range(6):
            yield Coloring(Graph(n,(),False),k,(),kind)
    yield Coloring(Graph(3,((0,1),(1,2)),False),3,(),kind)
    yield Coloring(Graph(4,tuple((a,b) for a in range(4) for b in range(a+1,4)),False),3,(),kind)


def audit(entries):
    report = Counter()
    for entry in entries:
        for p in fixtures(entry['source']):
            r = build_reduction(entry['id'],p)
            n = p.graph.nvertices
            width = max(1,(min(n,p.colors)-1).bit_length())
            assert r.target.parameters==predict_parameters(entry,p)
            assert p.parameters['color_bits']==width
            source = set(oracle_models(p))
            images = set()
            for w in source:
                assert not w or w[0]==0
                out = r.encode(w)
                assert out[:n*width]==tuple(bool(a & (1 << j)) for a in w for j in range(width))
                assert r.decode(out)==w and out not in images
                images.add(out)
            assert set(models(r.target))==images
            if not p.graph.edges:
                for i in range(n):
                    assert {w[i] for w in source}==set(range(min(i+1,p.colors)))
            report['profiles'] += 1
            report['witness_pairs'] += len(source)
            report['positive' if source else 'negative'] += 1
    return dict(report)


def main():
    memory = limit_memory(1450)
    entries = selected(registry())
    assert len(entries)==4
    replay = audit(entries)
    namespace = 'AuditedNormalizedColorLayout'
    program = f'import NormalizedColorLayout\nnamespace {namespace}\nend {namespace}\n'
    with checked_build(ROOT,modules=('NormalizedColorLayout',),inputs=INPUTS,receipts=(),
                       local_roots=(HERE,ROOT/'research/clique_partitions'),namespace=namespace,
                       generated=program,declarations=DECLARATIONS) as (_, metadata):
        pass
    result = dict(successful=True,replay=replay,direct_variants=[r['id'] for r in entries],
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(result['replay'],flush=True)


if __name__=='__main__':
    main()
