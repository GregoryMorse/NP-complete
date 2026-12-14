"""Convert local inputs using the registered constructors inside a browser worker."""

from io import StringIO
import json

from np.atlas.constructions import EXTRA, make_step, predict_tour
from np.atlas.ports import record_wiring, wiring
from np.model import CNF
from np.competitive_sat import read_dimacs
from np.formulas import predict_parameters
from np.graphs import Graph
from np.lab import oracle_models, relation_ids
from np.reductions import count_factor
from np.registry import registry
from np.testing.fixtures import decode_instance, encode_instance

MAX_INPUT = 256 * 1024
MAX_OUTPUT = 4 * 1024 * 1024
ENTRIES = {r['id']: r for r in registry()['implementations']} | EXTRA


def compact(value):
    return json.dumps(value, separators=(',', ':'), allow_nan=False)


def graph_input(text, source, k):
    from np.classic import VertexSubset
    from np.families.models import Coloring
    from np.rubin import HamiltonianPath

    header, edges = None, []
    for line in text.splitlines():
        fields = line.split()
        if not fields or fields[0] == 'c':
            continue
        if fields[:2] == ['p', 'edge'] and len(fields) == 4 and header is None:
            header = int(fields[2]), int(fields[3])
        elif fields[0] == 'e' and header is not None and len(fields) == 3:
            edges.append((int(fields[1])-1, int(fields[2])-1))
        else:
            raise ValueError('Expected p edge N M followed by e U V lines.')
    if header is None or header[1] != len(edges):
        raise ValueError('Missing graph header or incorrect edge count.')
    if header[0] > 10000:
        raise ValueError('Graph exceeds the browser vertex limit.')
    graph = Graph(header[0], tuple(edges), False)
    if len(graph.edges) != len(edges):
        raise ValueError('Remove duplicate undirected edges.')
    if source == 'undirected-hamiltonian-cycle':
        return graph
    if source == 'undirected-hamiltonian-path':
        return HamiltonianPath(graph)
    if source == '3-coloring':
        return Coloring(graph, 3, (), source)
    if source in ('graph-coloring', 'clique', 'independent-set', 'vertex-cover'):
        if not k or not str(k).isdigit() or int(k) > 10000:
            raise ValueError('Enter an integer k from 0 to 10,000.')
        if source == 'graph-coloring':
            return Coloring(graph, int(k), (), source)
        return VertexSubset(graph, int(k), source)
    raise ValueError('This source needs more than a graph. Import its Instance JSON.')


def check_fields(value, key=''):
    if isinstance(value, dict):
        for field, part in value.items():
            check_fields(part, field)
    elif isinstance(value, list):
        for item in value:
            check_fields(item, key)
    elif type(value) is int:
        if value.bit_length() > 4096:
            raise ValueError('Integer exceeds 4,096 bits.')
        dimensions = ('nvertices', 'nvars', 'colors', 'universe', 'ninputs', 'part_size', 'part_sizes')
        if (key in dimensions or key.endswith('_bits') or key.endswith('width')) and abs(value) > 100000:
            raise ValueError(f'{key} exceeds the browser limit.')


def parse_instance(text, source, k=''):
    if len(text.encode()) > MAX_INPUT:
        raise ValueError('Input exceeds 256 KiB.')
    text = text.lstrip('\ufeff').strip()
    if not text:
        raise ValueError('Paste an instance or select a file.')
    if text.startswith('{'):
        payload = json.loads(text)
        if payload.get('schema') == 'np.atlas.trace/v1':
            payload = payload['stages'][-1]['instance']
        check_fields(payload)
        instance = decode_instance(payload)
    elif source in ('sat', '3sat'):
        instance = read_dimacs(StringIO(text))
        if source == '3sat' and not instance.is_3cnf:
            raise ValueError('3SAT accepts clauses of width at most three. Choose SAT for longer clauses.')
    else:
        instance = graph_input(text, source, k)
    if source not in relation_ids(instance):
        raise ValueError(f'The imported model does not match the selected source ({source}).')
    return instance


def check_size(params, context):
    for field in ('n', 'n_v', 'm', 'm_e', 'm_a', 'L', 'nnz', 't', 'I', 'n_G', 'n_H',
                  'witness_bits', 'integer_payload_bits'):
        size = params.get(field)
        if type(size) is int and size > (4000000 if field == 'integer_payload_bits' else 100000):
            raise ValueError(f'{context} exceeds the browser limit for {field}. Try a smaller instance.')
    if params.get('n', 0) * params.get('m', 0) > 500000 and 'nnz' in params:
        raise ValueError(f'{context} would create too large a dense matrix.')


def sample(p):
    """Only try the small independent oracles. Conversion never requires solving."""
    if p.parameters.get('witness_bits', p.parameters.get('n_v', 17)) > 16:
        return None, []
    try:
        words = list(oracle_models(p, max_boolean_bits=9, max_vertices=6, max_color_assignments=512))
    except ValueError:
        return None, []
    return len(words), words[:8]


def convert(request):
    source, target = request['source'], request['target']
    p = parse_instance(request['text'], source, request.get('k'))
    check_size(p.parameters, source)
    count, words = sample(p)
    stages, factors, ports = [], [], {}
    relation = source

    def stage():
        return dict(relation=relation, instance=compact(encode_instance(p)),
                    parameters=compact(p.parameters), count=None if count is None else str(count),
                    witnesses=words)

    stages.append(stage())
    for i, key in enumerate(request['steps']):
        base = key.removeprefix('AT-min-')
        entry = ENTRIES[base]
        if entry['source'] != relation:
            raise ValueError('Mismatched conversion step.')
        if base != key and entry['target']=='max-cut':
            from np.research.atlas.terminal import cut_dimensions, cut_recipe
            recipe = cut_recipe(p)
            if recipe['case']=='general':
                n, m, _ = cut_dimensions(recipe)
                check_size(dict(n_v=n, m_e=m), key)
            r = make_step(key, p)
        elif entry['function']=='clause_choices':
            from np.research.subset_choices.routes import dimensions
            n,m,*_ = dimensions(p,entry['target'],entry['contract'])
            check_size(dict(n_v=n,m_e=m),key)
            # The complement constructor also builds a conflict graph first.
            if entry['target']=='clique':
                check_size(dict(m_e=n*(n-1)//2-m),key)
            r = make_step(key,p)
        elif entry['function'] == 'asserted_cnf':
            # Linear in the capped input tape. Inspect the emitted CNF once.
            r = make_step(key, p)
            check_size(r.target.parameters, key)
        else:
            predicted = predict_tour(entry, p) if key in EXTRA else predict_parameters(entry, p)
            check_size(predicted, key)
            r = make_step(key, p)
        if base != key:
            check_size(r.target.parameters, key)
        factor = None if r.counting == 'decision_only' else count_factor(r)
        factors.append(None if factor is None else str(factor))
        record_wiring(ports, i, key, wiring(r))
        mapped = []
        if r.encode:
            for w in words:
                y = r.encode(w)
                if not r.target.accepts(y) or (factor and r.decode(y) != w):
                    raise AssertionError(f'Witness check failed at {key}.')
                mapped.append(y)
        words = mapped
        extensions = None
        small_choice = entry['function']=='clause_choices' and r.target.parameters.get('n_v',99)<=14
        if factor is None and (small_choice or isinstance(r.target, CNF) and r.target.nvars <= 9):
            # Enumerate the entire small target. Only group extensions for
            # displayed source witnesses, which can be a truncated sample.
            targets = list(oracle_models(r.target, max_vertices=14))
            groups = {w: [] for w in stages[-1]['witnesses']}
            for y in targets:
                original = r.decode(y)
                if original in groups:
                    groups[original].append(y)
            extensions = list(groups.values())
            words = [group[0] for group in extensions]
            count = len(targets)
        else:
            count = count * factor if count is not None and factor is not None else None
        p, relation = r.target, r.target_id
        stages.append(stage())
        if extensions is not None:
            stages[-1]['extensions'] = extensions
        if sum(len(n['instance']) for n in stages) > MAX_OUTPUT:
            raise ValueError(f'Conversion through {key} exceeds 4 MiB. Try a smaller instance.')
    if relation != target:
        raise ValueError('Route did not reach the selected target.')
    return compact(dict(stages=stages, factors=factors, ports=ports))
