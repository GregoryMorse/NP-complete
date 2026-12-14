"""Compile a self-contained offline explorer from the public reduction registry."""

import argparse
import base64
from collections import Counter
import gzip
import json
from pathlib import Path

from np.atlas.constructions import EXTRA, alternatives, formula, make_step
from np.atlas.ports import record_wiring, wiring
from np.atlas.proofs import evidence
from np.research.atlas.scopes import FAMILIES, plans, summary
from np.families.boolean import CircuitSAT
from np.families.deletions import GraphDeletion, models as deletion_models
from np.formulas import formula_spec
from np.graphs import Graph, cycles
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import catalog, registry
from np.routing import route_registry
from np.testing.fixtures import cases, decode_instance, encode_instance

HERE = Path(__file__).resolve().parent
NP = HERE.parent
OUTPUT = NP.parent / 'docs/atlas/index.html'
VERSION = 1


# Keep big integers in the original JSON text. A JavaScript number may be lossy.
def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'), allow_nan=False)


def descriptors(data, selected, scopes=None):
    entries = list(alternatives()) + data['implementations'] + route_registry()['routes']
    choices = list(plans(entries))
    if scopes is not None:
        scopes.update((e['id'], e) for e in choices)
    extra = [e for e in choices if e['id'].startswith('AT-min-')]
    entries = [e for e in extra if e['target'] not in ('3sat','sat')] + entries + [
        e for e in extra if e['target'] in ('3sat','sat')]
    ids = set()
    for e in entries:
        s, t = e['source'], e['target']
        if s not in selected or t.removeprefix('normalized-') not in selected or e['status'] != 'tested':
            continue
        if e['id'] in ids:
            raise ValueError(f"duplicate reduction {e['id']}")
        ids.add(e['id'])
        yield dict(id=e['id'], source=s, target=t, counting=e['counting'],
                   steps=e.get('steps', [e['id']]))
    for s in selected:
        if not any(r['source'] == r['target'] == s and r['id'] in ids for r in entries):
            yield dict(id='identity:'+s, source=s, target=s, counting='bijective', steps=[])


CIRCUITS = {
    'and': CircuitSAT(2, (('and', (0, 1)),), 2),
    'xor': CircuitSAT(2, (('xor', (0, 1)),), 2),
    'imply': CircuitSAT(2, (('not', (0,)), ('or', (2, 1))), 3),
    'nimply': CircuitSAT(2, (('not', (1,)), ('and', (0, 2))), 3),
    'cimply': CircuitSAT(2, (('not', (1,)), ('or', (0, 2))), 3),
    'cnimply': CircuitSAT(2, (('not', (0,)), ('and', (2, 1))), 3),
    'shared': CircuitSAT(3, (('xor', (0, 1)), ('not', (2,)), ('or', (3, 4))), 5),
    'mixed': CircuitSAT(3, (('not', (0,)), ('or', (3, 1)), ('xor', (1, 2)), ('and', (4, 5))), 6),
    'wideOr': CircuitSAT(4, (('or', (0, 1, 2, 3)),), 4),
}


def smaller_cases():
    """Shorter source tapes for routes whose full examples grow too large."""
    from np.classic import VertexSubset
    from np.families.color_lists import ListColoring3, Precoloring3
    from np.families.models import MaxSAT, SteinerTree
    from np.families.quadratic import QUBO
    from np.families.set_matching import SetPacking
    from np.families.walks import LongestWalk
    from np.set_cover import BoundedSetSystem

    pair = Graph(2, ((0, 1),), False)
    triangle = Graph(3, ((0, 1), (0, 2), (1, 2)), False)
    point = Graph(1, (), False)
    return {
        'vertex-cover': VertexSubset(pair, 2, 'vertex-cover'),
        'independent-set': VertexSubset(pair, 0, 'independent-set'),
        'clique': VertexSubset(Graph(2, (), False), 0, 'clique'),
        'list-3-coloring': ListColoring3(point, ((0, 1),)),
        'precoloring-extension-3': Precoloring3(point),
        'maxsat': MaxSAT(CNF(2, ((1, -2),)), 1),
        'qubo-threshold': QUBO(2, (-1, -1), (), 0, -1, 1, 1, 1),
        'set-cover': BoundedSetSystem(1, ((0,), (0,)), 2, 'set-cover'),
        'set-packing': SetPacking(1, ((0,), (0,)), 0),
        'longest-cycle': LongestWalk(triangle, 3, 'longest-cycle'),
        'steiner-tree': SteinerTree(Graph(3, ((0,1),(0,2)), False), (1,1), (0,), 1, 1, 1),
    }


def illustrations():
    for name, p in CIRCUITS.items():
        yield 'circuit-sat', name, p
    for key in ('3sat', 'sat'):
        yield key, 'paired', CNF(3, ((1,-2,3),(-1,2,-3)))
        yield key, 'binary', CNF(2, ((1, -2),))
        yield key, 'ternary', CNF(3, ((1, -2, 3),))
        yield key, 'equivalent', CNF(2, ((1, -2), (-1, 2)))
        yield key, 'unused', CNF(1, ())
        yield key, 'signed', CNF(3, ((1, -2, 3), (-1, 2)))
        yield key, 'eight', CNF(3, tuple((a, b, c) for a in (1, -1) for b in (2, -2) for c in (3, -3)))
    yield 'sat', 'wide', CNF(4, ((1, -2, 3, 4),))
    for case in cases().values():
        for role, name in [('nontrivial', 'fixture'), ('positive-minimal', 'positive'),
                           ('negative-minimal', 'negative')]:
            if role in case.roles:
                yield case.problem, name, case.instance


def decision_fibers(r, inputs):
    """Enumerate the target independently and group it with the real decoder."""
    from np.classic import VertexSubset, subset_models
    if isinstance(r.target, VertexSubset):
        outputs = subset_models(r.target)
    elif isinstance(r.target, Graph):
        outputs = cycles(r.target)
    elif isinstance(r.target, GraphDeletion):
        outputs = deletion_models(r.target)
    else:
        outputs = oracle_models(r.target)
    groups = {w: [] for w in inputs}
    seen = set()
    for y in outputs:
        if y in seen or not r.target.accepts(y):
            raise AssertionError(f'invalid target enumeration for {r.id}')
        seen.add(y)
        groups[r.decode(y)].append(y)
    if not all(groups.values()):
        raise AssertionError(f'example lacks a target extension for {r.id}')
    return list(groups.values())


class Pool:
    """Intern common prefixes, verifying every displayed witness with its own model."""

    def __init__(self):
        self.nodes = []
        self.edges = {}
        self.lookup = {}

    def add(self, relation, p, count, words, extensions=None):
        # Instance text remains directly portable through np.testing.fixtures.
        payload = compact(encode_instance(p))
        if decode_instance(json.loads(payload)) != p or not all(p.accepts(w) for w in words):
            raise AssertionError(f'instance or witness mismatch at {relation}')
        n = dict(relation=relation, instance=payload, parameters=compact(p.parameters),
                 count=str(count), witnesses=words)
        if extensions is not None:
            n['extensions'] = extensions
        key = compact(n)
        if key not in self.lookup:
            self.lookup[key] = len(self.nodes)
            self.nodes.append(n)
        return self.lookup[key]

    def start(self, relation, p):
        words = list(oracle_models(p))
        return self.add(relation, p, len(words), words)

    def step(self, idx, key):
        if (idx, key) in self.edges:
            return self.edges[idx, key]
        node = self.nodes[idx]
        instance = decode_instance(json.loads(node['instance']))
        r = make_step(key, instance)
        if r.source_id != node['relation']:
            raise AssertionError(f'wrong path before {key}')
        factor = None if r.counting == 'decision_only' else count_factor(r)
        words = []
        groups = None
        if factor is None:
            groups = decision_fibers(r, node['witnesses'])
            count = sum(map(len, groups))
            words = [group[0] for group in groups]
        else:
            count = int(node['count']) * factor
            if not r.encode:
                raise AssertionError(f'missing forward witness map at {key}')
            for w in node['witnesses']:
                y = r.encode(w)
                if not r.target.accepts(y) or r.decode(y) != w:
                    raise AssertionError(f'witness round trip at {key}')
                words.append(y)
        dest = self.add(r.target_id, r.target, count, words, groups)
        self.edges[idx, key] = dest, factor, wiring(r)
        return self.edges[idx, key]

    def trace(self, route, start, required, worked=False):
        path, factors, ports = [start], [], {}
        for key in route['steps']:
            # Linear splits can display the same SAT inputs as their directed cycle prefix.
            split = route['source'] in ('sat', '3sat') and key in ('K25-dhc-dhp', 'K25-dhc-st', 'K25-dhc-uhp')
            if not required and key != 'H02' and not split:
                node = self.nodes[path[-1]]
                sizes = json.loads(node['parameters'])
                extended = worked and key.startswith('AT-min-') and route['target'] in (
                    'circuit-sat', 'binary-ilp', 'pseudo-boolean-sat', 'vertex-clique-partition',
                    'max-cut', 'qubo-threshold')
                cap = (65 if route['target']=='vertex-clique-partition' else 240) if extended else 40
                if len(node['instance']) > (6000 if extended else 2000) or max((v for k, v in sizes.items()
                        if k in ('n', 'n_v', 'm', 'm_e', 'witness_bits') and type(v) is int), default=0) > cap:
                    return None
            dest, scale, links = self.step(path[-1], key)
            record_wiring(ports, len(factors), key, links)
            if not required and len(self.nodes[dest]['instance']) > (240000 if worked else 26000):
                return None
            path.append(dest)
            factors.append(None if scale is None else str(scale))
        if self.nodes[path[-1]]['relation'] != route['target']:
            raise AssertionError(route)
        return dict(path=path, factors=factors, ports=ports)


def snapshot():
    data = registry()
    selected = data['frontier']['implemented_problem_ids']
    info = {r['id']: r for r in catalog()}
    problems = {s: dict(question=info[s]['question'], rank=int(info[s]['rank'])) for s in selected}
    scopes = {}
    routes = list(descriptors(data, selected, scopes))
    steps = {}
    for entry in [*EXTRA.values(), *data['implementations']]:
        spec = formula(entry) if entry['id'] in EXTRA else formula_spec(entry)
        steps[entry['id']] = dict(source=entry['source'], target=entry['target'],
            function=entry['function'], counting=entry['counting'], formula=spec)
    for choice in scopes.values():
        key = choice['steps'][-1]
        if key.startswith('AT-min-'):
            base = steps[key.removeprefix('AT-min-')]
            steps[key] = dict(base, function='terminal / '+base['function'],
                formula=dict(baseline=base['formula'], optimization=FAMILIES[choice['family']][3]))
            if choice['family'] == 'square':
                steps[key]['formula']['general'] = ('For the normalized polynomial, d positive pairs and '
                    'c = sum(abs(weights)) - d copies. V = 1 + variables + 3c, E = d + 5c. '
                    'Threshold = normalized soft threshold + 4c. Units and constants use the baseline.')
            if choice['source']=='steiner-tree' and choice['target']=='3sat':
                steps[key]['formula']['star'] = ('One terminal incident to every edge. If the total fits, n=m_e with no rows. '
                    'If uniform cost equals budget and m_e <= 256, n=m_e with choose(n,2) binary clauses.')
    pool = Pool()
    examples = {s: {} for s in selected}
    for s, name, p in illustrations():
        if s in examples:
            examples[s][name] = pool.start(s, p)
    small = smaller_cases()
    for i, route in enumerate(routes):
        route['examples'] = {}
        for name, start in examples[route['source']].items():
            if name=='paired' and not route['id'].startswith(('AT-choice-','K25-sum-','K25-color-')):
                continue
            if name in CIRCUITS and route['target'] not in ('sat', '3sat', 'circuit-sat'):
                continue
            required = name in ('positive', 'negative')
            result = pool.trace(route, start, required, worked=name=='fixture' and route['id'] in scopes)
            if result is not None:
                route['examples'][name] = result
        if route['id'] in scopes and 'fixture' not in route['examples']:
            s = route['source']
            route['examples']['compact'] = pool.trace(route, pool.start(s, small[s]), True)
        if i % 200 == 0:
            print(i, route['id'], len(pool.nodes), flush=True)
    # Large discarded examples should never be shipped in the page.
    used = sorted({i for r in routes for t in r['examples'].values() for i in t['path']})
    index = {i:j for j,i in enumerate(used)}
    for r in routes:
        for t in r['examples'].values():
            t['path'] = [index[i] for i in t['path']]
    pairs = {(r['source'],r['target']) for r in routes}
    if not all((s,t) in pairs for s in selected for t in selected):
        raise AssertionError('missing selected raw pair')
    print(len(routes), 'routes', len(used), 'instances', Counter(k for r in routes for k in r['examples']))
    return dict(schema=VERSION, problems=problems, steps=steps, routes=routes, terminal=summary(scopes),
                nodes=[pool.nodes[i] for i in used])


def package(dataset):
    """Decouple large targets from the initial page load, without truncating exports."""
    nodes = []
    for node in dataset['nodes']:
        text = node['instance']
        if len(text) > 400000:
            # One large TSP matrix alone has over 26 million entries.
            if node['relation'] == 'tsp':
                p = json.loads(text)['fields']
                view = dict(model='TSP', fields={**p, 'weights': [r[:16] for r in p['weights'][:16]]})
            else:
                view = json.loads(text)
                if 'graph' not in view['fields']:
                    raise ValueError(f"add a preview for large {view['model']} instances")
                graph = view['fields']['graph']['fields']
                graph['edges'] = graph['edges'][:1000]
            node = dict(node, instance=compact(view), full=base64.b64encode(
                gzip.compress(text.encode(), compresslevel=6, mtime=0)).decode())
        nodes.append(node)
    return dict(dataset, nodes=nodes)


def converter_archive():
    """Bundle the same registered implementation used by the desktop lab."""
    import io
    import zipfile

    modules = """__init__ model reductions solvers graphs hamiltonian tsp rubin formulas
        routing circuits classic set_cover competitive_sat lab registry oracles classic_sizes
        set_sizes counting_contracts tsp_sizes testing/__init__ testing/fixtures
        atlas/__init__ atlas/ports atlas/convert atlas/constructions
        research/atlas/terminal research/circuits/asserted research/hamiltonian_ports/components research/exact_one_reverse/compact
        research/bijective_context research/subset_choices/routes""".split()
    files = [NP/'reductions.json', *(NP/(m+'.py') for m in modules)]
    for package in ('encodings', 'families', 'transforms', 'preprocessing'):
        files.extend(sorted((NP/package).glob('*.py')))
    output = io.BytesIO()
    with zipfile.ZipFile(output, 'w') as archive:
        for path in files:
            name = 'np/' + path.relative_to(NP).as_posix()
            archive.writestr(zipfile.ZipInfo(name), path.read_text(encoding='utf-8'),
                             compress_type=zipfile.ZIP_DEFLATED)
    return base64.b64encode(output.getvalue()).decode()


def render(dataset):
    atlas = json.loads((NP/'optimality_atlas.json').read_bytes())
    routes, proofs = evidence(atlas, dataset['routes'], dataset['nodes'], dataset['terminal'])
    dataset = dict(dataset, routes=routes, proofs=proofs, converter=converter_archive())
    payload = base64.b64encode(gzip.compress(compact(package(dataset)).encode(), compresslevel=6, mtime=0))

    def read(name):
        return (HERE/name).read_text(encoding='utf-8')
    mark = 'data:image/svg+xml;base64,' + base64.b64encode(OUTPUT.with_name('icon.svg').read_bytes()).decode()
    return (read('index.html').replace('ATLAS_MARK', mark).replace('/*STYLES*/', read('style.css'))
            .replace('/*APP*/', '\n'.join(read(name+'.js') for name in
                     ('layouts','render','proofs','import','gadgets','studies','gallery','app')))
            .replace('DATA_PAYLOAD', payload.decode('ascii')))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=OUTPUT)
    parser.add_argument('--cache', type=Path, help='save the generated dataset for UI development')
    parser.add_argument('--from-cache', type=Path, help='reuse a local dataset for UI development')
    args = parser.parse_args()
    limit_memory(1500)
    data = json.loads(args.from_cache.read_bytes()) if args.from_cache else snapshot()
    if args.cache:
        args.cache.parent.mkdir(parents=True, exist_ok=True)
        args.cache.write_bytes(compact(data).encode())
    page = render(data).encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(page)
    print(len(page), 'HTML bytes, peak process bytes', peak_memory())


if __name__ == '__main__':
    main()
