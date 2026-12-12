"""Replay registered subset and set-packing maps with exact model counts."""

from itertools import combinations, product
import json
import re
from subprocess import TimeoutExpired

from np.classic import VertexSubset
from np.families.set_matching import SetPacking
from np.formal.check_csp_graph_maps import route_samples
from np.formal.check_csp_routes import check_profiles, validate_generation
from np.formal.check_numeric_ilp import strict_equal
from np.formal.generate_subset_destinations import NAMESPACE, compile_subset_destinations, subset_destinations
from np.graphs import Graph
from np.registry import build_reduction
from np.routing import route_registry


PACKING_CASES = (
    (0, (), 0), (0, ((), ()), 2), (1, ((0,), (0,), ()), 2), (2, ((0,), (1,), (0, 1)), 3),
    (129, ((), (128,), (128,)), -1),
)


def samples(problem):
    if problem == 'set-packing':
        return (SetPacking(u, sets, k) for u, sets, k in PACKING_CASES)
    return route_samples(problem)


def graph_cases():
    for n in range(4):
        for mask in range(2**(n*(n-1)//2)):
            for k in range(-1,n+2):
                yield n,mask,k
    yield 3,7,-(2**127)
    yield 3,7,2**127


def packing_cases():
    for rows, universe in product(range(4), range(3)):
        for bitmap in range(2**(rows*universe)):
            sets = tuple(tuple(i for i in range(universe) if bitmap & (1 << (r*universe+i))) for r in range(rows))
            for k in range(-1,rows+2):
                yield universe,sets,k
    yield from PACKING_CASES
    yield 129,((0,0,128),(128,),()),-(2**127)
    yield 129,((0,0,128),(128,),()),2**127


def subset_case(n, mask, bound):
    edges = tuple(pair for i, pair in enumerate(combinations(range(n),2)) if mask & (1 << i))
    return VertexSubset(Graph(n,edges,False),bound,'independent-set')


def fixture_file(path):
    graphs = [[n,[mask,k]] for n,mask,k in graph_cases()]
    packings = [[u,[sets,k]] for u,sets,k in packing_cases()]
    path.write_text(json.dumps([graphs,packings]), encoding='utf-8')
    return path


def check_bridges(output):
    inputs = {'SM02':[subset_case(*r) for r in graph_cases()],
              'SM01':[SetPacking(*row) for row in packing_cases()]}
    lines = output.splitlines()
    records = [dict(id=identifier, source=source, steps=[identifier])
               for identifier, source in (('SM02','independent-set'),('SM01','set-packing'))]
    all_inputs = [(r['id'],p) for r in records for p in inputs[r['id']]]
    if len(lines) != 2*len(all_inputs):
        raise AssertionError('wrong number of direct bridge fixtures')
    for position,(identifier, source) in enumerate(all_inputs):
        strict_equal(json.loads(lines[2*position+1]), build_reduction(identifier,source).target.parameters)
    inputs_by_source = {'independent-set':inputs['SM02'], 'set-packing':inputs['SM01']}
    stats = check_profiles('\n'.join(lines[::2]), records, inputs_by_source.__getitem__, build=build_reduction)
    stats['primitives'] = stats.pop('routes')
    return stats


def check_routes(output):
    return check_profiles(output, subset_destinations(route_registry()), samples)


def replay_routes(run, root, work):
    """Replay every generated probe in its original order, with bounded Lean runs."""
    main = 'def main : IO Unit := do\n'
    source = (root / 'SubsetDestinationFixtures.lean').read_text(encoding='utf-8')
    header, separator, body = source.partition(main)
    if not separator:
        raise AssertionError('missing subset destination fixture entry point')
    setup = {}
    probes = []
    for line in body.splitlines():
        binding = re.fullmatch(r'  let (\w+) ← IO\.ofExcept \w+', line)
        probe = re.fullmatch(r'  probes "([^"]+)" (.+)', line)
        if binding and not probes and binding[1] not in setup:
            setup[binding[1]] = line
        elif probe:
            probes.append((probe[1], probe[2], line))
        elif line.strip():
            raise AssertionError(f'unknown subset destination fixture line: {line}')
    routes = subset_destinations(route_registry())
    if [route_id for route_id, _, _ in probes] != [route['id'] for route in routes]:
        raise AssertionError('subset destination probes differ from the registry')

    outputs = []
    for offset in range(0, len(probes), 4):
        batch = probes[offset:offset + 4]
        words = set(re.findall(r'\b\w+\b', ' '.join(args for _, args, _ in batch)))
        lines = [line for name, line in setup.items() if name in words]
        lines.extend(line for _, _, line in batch)
        path = work / f'SubsetDestinationBatch{offset // 4 + 1}.lean'
        path.write_text(header + main + '\n'.join(lines) + '\n', encoding='utf-8')
        try:
            outputs.append(run('-j', '1', '--run', str(path), timeout=600).rstrip('\n'))
        except TimeoutExpired as error:
            route_ids = ', '.join(route_id for route_id, _, _ in batch)
            raise RuntimeError(f'subset destination replay timed out for {route_ids}') from error
    return check_routes('\n'.join(outputs))


def check_generation(root, audited):
    return validate_generation(root, audited, compile_subset_destinations, f'GraphSubset/{NAMESPACE}.lean',
                               'SubsetDestinationFixtures.lean', NAMESPACE)
