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


def descriptors(data, selected):
    entries = list(alternatives()) + data['implementations'] + route_registry()['routes']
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


def illustrations():
    for key in ('3sat', 'sat'):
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
    if isinstance(r.target, Graph):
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

    def trace(self, route, start, required):
        path, factors, ports = [start], [], {}
        for key in route['steps']:
            # Linear splits can display the same SAT inputs as their directed cycle prefix.
            split = route['source'] in ('sat', '3sat') and key in ('K25-dhc-dhp', 'K25-dhc-st', 'K25-dhc-uhp')
            if not required and key != 'H02' and not split:
                node = self.nodes[path[-1]]
                sizes = json.loads(node['parameters'])
                if len(node['instance']) > 2000 or max((v for k, v in sizes.items()
                        if k in ('n', 'n_v', 'm', 'm_e', 'witness_bits') and type(v) is int), default=0) > 40:
                    return None
            dest, scale, links = self.step(path[-1], key)
            record_wiring(ports, len(factors), key, links)
            if not required and len(self.nodes[dest]['instance']) > 26000:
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
    routes = list(descriptors(data, selected))
    steps = {}
    for entry in [*EXTRA.values(), *data['implementations']]:
        spec = formula(entry) if entry['id'] in EXTRA else formula_spec(entry)
        steps[entry['id']] = dict(source=entry['source'], target=entry['target'],
            function=entry['function'], counting=entry['counting'], formula=spec)
    pool = Pool()
    examples = {s: {} for s in selected}
    for s, name, p in illustrations():
        if s in examples:
            examples[s][name] = pool.start(s, p)
    for i, route in enumerate(routes):
        route['examples'] = {}
        for name, start in examples[route['source']].items():
            required = name in ('positive', 'negative')
            result = pool.trace(route, start, required)
            if result is not None:
                route['examples'][name] = result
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
    return dict(schema=VERSION, problems=problems, steps=steps, routes=routes,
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
        research/hamiltonian_ports/components research/exact_one_reverse/compact""".split()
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
    routes, proofs = evidence(atlas, dataset['routes'], dataset['nodes'])
    dataset = dict(dataset, routes=routes, proofs=proofs, converter=converter_archive())
    payload = base64.b64encode(gzip.compress(compact(package(dataset)).encode(), compresslevel=6, mtime=0))

    def read(name):
        return (HERE/name).read_text(encoding='utf-8')
    return (read('index.html').replace('/*STYLES*/', read('style.css'))
            .replace('/*APP*/', read('render.js') + '\n' + read('proofs.js') + '\n' + read('import.js') + '\n' + read('app.js'))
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
