"""Audit the identity and shape-preserving inclusion adapters."""

from collections import Counter
import json

from np.families.coloring import Coloring
from np.graphs import Graph
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.research.triples.verify import ROOT, samples


RECEIPT = 'results/shape-adapters-lean.json'
SPECS = {
    'R01-sat': ('sat','sat','identity','sat'),
    'R01-3sat': ('3sat','3sat','identity','three'),
    'H00-dhc': ('directed-hamiltonian-cycle','directed-hamiltonian-cycle','graph_identity','cycle'),
    'H00-uhc': ('undirected-hamiltonian-cycle','undirected-hamiltonian-cycle','graph_identity','cycle'),
    'B05-positive-1-in-3sat': ('positive-1-in-3sat','1-in-3sat','triple_inclusion','signedExactOne'),
    'B05-positive-nae-3sat': ('positive-nae-3sat','nae-3sat','triple_inclusion','signedNae'),
    'B05-normalized-positive-nae-3sat': ('normalized-positive-nae-3sat','normalized-nae-3sat',
                                        'triple_inclusion','signedNormalizedNae'),
    'K25-color-inclusion-normalized-': ('normalized-3-coloring','normalized-graph-coloring',
                                      'color_inclusion','normalizedColor'),
}
DECLARATIONS = tuple('NPFormal.ShapeAdapters.'+name for name in dict.fromkeys(s[3] for s in SPECS.values()))
INPUTS = ('research/verify_shape_adapters.py','research/triples/verify.py','model.py','reductions.py',
          'hamiltonian.py','graphs.py','transforms/boolean.py','transforms/coloring.py',
          'families/boolean.py','families/coloring.py','registry.py','reductions.json')


def fixtures(source):
    if source in ('sat','3sat'):
        cap = 3 if source=='3sat' else None
        for n,rows in ((0,()),(0,((),)),(3,()),(3,((1,-1,1),(3,))),
                       (3,tuple(tuple(i+1 if d & (1 << i) else -i-1 for i in range(3)) for d in range(8)))):
            yield CNF(n,rows,cap)
        return
    if 'hamiltonian-cycle' in source:
        directed = source=='directed-hamiltonian-cycle'
        for n in range(4):
            edges = tuple((i,j) for i in range(n) for j in range(n) if i!=j and (directed or i<j))
            for mask in range(1 << len(edges)):
                yield Graph(n,tuple(e for i,e in enumerate(edges) if mask & (1 << i)),directed)
        return
    if source=='normalized-3-coloring':
        for n in range(5):
            edges = tuple((a,b) for b in range(n) for a in range(b))
            for mask in range(1 << len(edges)):
                yield Coloring(Graph(n,tuple(e for j,e in enumerate(edges) if mask & (1 << j)),False),3,(),source)
        return
    yield from samples(source,direct=True)


def python_replay():
    entries = {row['id']:row for row in registry()['implementations']}
    profiles = {}
    for identifier,(source,target,function,_) in SPECS.items():
        entry = entries[identifier]
        assert (entry['source'],entry['target'],entry['function'],entry['counting'])==(source,target,function,'bijective')
        stats = Counter()
        for p in fixtures(source):
            r = build_reduction(identifier,p)
            shapes = p.parameters | ({'kind':target} if 'kind' in p.parameters else {})
            if function=='triple_inclusion':
                shapes.update(positive=False,distinct_variables=False)
            assert r.target.parameters==shapes
            words = set(oracle_models(p))
            assert words==set(oracle_models(r.target))
            assert all(r.encode(w)==r.decode(w)==w for w in words)
            stats['profiles'] += 1
            stats['positive' if words else 'negative'] += 1
            stats['witness_pairs'] += len(words)
        assert stats['positive'] and stats['negative']
        profiles[identifier] = dict(stats)
    return profiles


def main():
    memory = limit_memory(1450)
    replay = python_replay()
    roots = tuple(ROOT/'research'/name for name in ('','triples','clique_partitions','color_tables'))
    namespace = 'AuditedShapeAdapters'
    with checked_build(ROOT,modules=('ShapeAdapters',),inputs=INPUTS,receipts=(),local_roots=roots,
                       namespace=namespace,generated=f'import ShapeAdapters\nnamespace {namespace}\nend {namespace}\n',
                       declarations=DECLARATIONS) as (_, metadata):
        pass
    result = dict(successful=True,replay=replay,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(replay,flush=True)


if __name__=='__main__':
    main()
