"""Verify the registered domination adapters and their typed compositions."""

from copy import deepcopy
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.domination import DominatingSet
from np.formal.check_csp_routes import normalize, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.set_cover_ilp.verify import packet as base_packet, rows, samples as base_samples
from np.routing import build_route, route_registry

from .routes import IMPORTS, NAMESPACE, PRIMARY, PROBE_IMPORTS, STEPS, generate, route_rows


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / 'formal'
GRAPH_CASES = ((0, 0, 0), (0, 0, -1), (1, 0, 0), (1, 0, 1),
               (3, 0, 2), (3, 3, 1), (3, 7, 2))
EXTRA_GRAPHS = ((4, 33, 2), (4, 33, 1), (3, 7, -(2**127)), (3, 3, 2**127))
EXTRA_CNF = (CNF(1, ((1,), (-1,))), CNF(1, ((1, 1), (1, 1))),
             CNF(1, ((1, -1, 1),)), CNF(2, ((-1,),)), CNF(2, ()), CNF(1, ((1,), ())))
LONG = CNF(3, ((1, -2, 3, -1, -2),))


def samples(domain, direct):
    if domain == 'dominating-set':
        cases = GRAPH_CASES + EXTRA_GRAPHS if direct else GRAPH_CASES
        return (DominatingSet(Graph(n, tuple(pair for bit, pair in enumerate(combinations(range(n), 2))
                                             if mask & (1 << bit)), directed=False), bound)
                for n, mask, bound in cases)
    if direct:
        return tuple(base_samples(domain, False)) + EXTRA_CNF + ((LONG,) if domain == 'sat' else ())
    return base_samples(domain, False)


def packet(p):
    if isinstance(p, DominatingSet):
        return dict(n=p.graph.nvertices, bound=p.threshold, edges=[list(e) for e in p.graph.edges])
    return base_packet(p)


def expected(record, source, direct=False):
    identifier = record['id']
    built = build_reduction(identifier, source) if direct else build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    if direct:
        parameter_map = evaluate_formula(formula_spec(record), record, source)
        assert parameter_map == predict_parameters(record, source)
        assert all(target.parameters[key] == value for key, value in parameter_map.items())
    forward = rows(source, target, built.encode, built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target, source, built.decode, built.encode) if complete else []
    if complete:
        assert sorted([image, word, image] for word, image, _ in forward) == reverse
    return dict(route=identifier, source=packet(source), target=packet(target),
                factors=[1] if direct else [1]*len(record['steps']), source_worlds=world_count(source),
                target_worlds=capacity if complete else 0, complete=complete, forward=forward, reverse=reverse)


def replay(observed, routes, data):
    entries = {entry['id']: entry for entry in data['implementations']}
    reference = [expected(row, p) for row in routes for p in samples(row['source'], False)]
    direct = [expected(entries[key], p, True)
              for key, (domain, *_) in STEPS.items() for p in samples(domain, True)]
    reference.extend(direct)
    actual = [normalize(json.loads(line)) for line in observed]
    strict_equal(actual, reference)
    positive = next(i for i, row in enumerate(actual) if row['forward'])
    changed = deepcopy(actual[positive])
    changed['factors'][0] = 2
    try:
        strict_equal(changed, reference[positive])
    except AssertionError:
        pass
    else:
        raise AssertionError('Changed recovery factor was accepted')
    coverage = [row for row in direct if row['route'] == 'K25-dom-cover']
    saved_obligations = [row['source']['n']-row['target']['universe'] for row in coverage]
    saved_incidences = [
        row['source']['n']+2*len(row['source']['edges'])-sum(map(len,row['target']['sets']))
        for row in coverage
    ]
    assert all(value >= 0 for value in saved_obligations + saved_incidences)
    return dict(routes=len(routes), direct_primitives=len(STEPS), profiles=len(actual),
                direct_profiles=len(direct), complete_profiles=sum(r['complete'] for r in actual),
                positive_direct_profiles=sum(bool(r['forward']) for r in direct),
                source_worlds=sum(r['source_worlds'] for r in actual),
                target_worlds=sum(r['target_worlds'] for r in actual),
                forward_pairs=sum(len(r['forward']) for r in actual),
                reverse_pairs=sum(len(r['reverse']) for r in actual), rejected_corruptions=1,
                shrinking_cover_profiles=sum(value > 0 for value in saved_obligations),
                saved_cover_obligations=sum(saved_obligations), saved_cover_incidences=sum(saved_incidences))


def main():
    memory = limit_memory(1200)
    pin = FORMAL / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = FORMAL / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    roots = (HERE, HERE.parent / 'set_cover_ilp', FORMAL, FORMAL / 'vendor/palomar')
    closure = local_proof_closure(IMPORTS + PROBE_IMPORTS, roots)
    tracked = tuple(p for _, p in closure) + (pin, HERE / 'routes.py', Path(__file__))
    tracked += tuple(ROOT / path for path in (
        'reductions.json', 'routes.json', 'routing.py', 'reductions.py', 'registry.py', 'formulas.py',
        'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'set_cover.py', 'set_sizes.py',
        'transforms/domination.py', 'families/domination.py', 'encodings/size_maps.py',
        'transforms/numeric.py', 'transforms/ilp_cnf.py', 'transforms/graph_maps.py',
        'transforms/constraints.py', 'transforms/set_matching.py', 'families/csp.py',
        'families/set_matching.py', 'families/numeric.py', 'families/graph_maps.py',
        'encodings/ilp_polarity.py', 'encodings/subset_sum.py', 'encodings/partition_forward.py',
        'research/set_cover_ilp/routes.py', 'research/set_cover_ilp/verify.py', 'optimality/memory.py',
        'research/lean_route_build.py',
        'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
        'formal/check_cover_routes.py', 'formal/check_csp_routes.py', 'formal/check_numeric_routes.py',
        'formal/check_subset_destinations.py', 'formal/check_csp_graph_maps.py', 'formal/check_numeric_ilp.py',
    )) + tuple(FORMAL.glob('generate_*.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    before = hashes()
    reuse = audited_library(ROOT, closure, before)
    data = registry()
    catalogue = route_registry()
    module, runner, route_names, route_ids = generate(data, catalogue)
    assert not any(FORBIDDEN.search(part) for part in (module, runner))
    names = []
    for primary in PRIMARY:
        source = (HERE / f'{primary}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), primary
        namespace = 'SatDomination' if primary == 'SatDominationSizes' else primary
        names.extend(f'NPFormal.{namespace}.{n}' for n in DECLARATIONS.findall(source))
    names.extend(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in route_names
                 for suffix in ('', '_factor', '_witnesses'))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='domination-proof-', dir=scratch) as temporary:
        work = Path(temporary)
        roots = (work, reuse[0]) if reuse else (work,)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=cwd,
                                 env=env, capture_output=True, text=True, encoding='utf-8', timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        if reuse:
            build_local(lean, ROOT, work, closure)
        else:
            print(f'Building {len(closure)} Lean source modules', flush=True)
            compile_proof_closure(executable, work, closure)
        generated = work / f'{NAMESPACE}.lean'
        generated.write_text(module, encoding='utf-8')
        lean(work, '-o', str(generated.with_suffix('.olean')), generated.name)
        audit = work / 'DominationAudit.lean'
        audit.write_text(f'import {NAMESPACE}\n'
                         + ''.join(f'#print axioms {name}\n' for name in names), encoding='utf-8')
        proofs = AXIOMS.findall(lean(work, audit.name))
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in proofs}
        assert len(proofs) == len(axioms) == len(names) and set(axioms) == set(names)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())

        main_def = 'def main : IO Unit := do\n'
        imports, calls = runner.split(main_def, 1)
        lines = calls.splitlines()
        setup = [line for line in lines if line.startswith('  let ')]
        lines = lines[len(setup):]
        observed = []
        fixture = work / 'DominationRouteFixtures.lean'
        for offset in range(0, len(lines), 6):
            print(f'Replaying registered fixtures {offset + 1} to {min(offset + 6, len(lines))}', flush=True)
            batch = setup + lines[offset:offset+6]
            fixture.write_text(imports + main_def + '\n'.join(batch) + '\n', encoding='utf-8')
            observed.extend(lean(work, '--run', fixture.name).splitlines())
        checked = replay(observed, route_rows(catalogue), data)
    assert before == hashes()
    assert not reuse or audited_library(ROOT, closure, before) is not None
    report = dict(successful=True, toolchain=version, sha256=before, audited_declarations=axioms,
                  cached_library_audit_sha256=reuse[1] if reuse else None,
                  routes=route_ids, route_steps={r['id']: r['steps'] for r in route_rows(catalogue)},
                  replay=checked, memory=memory, peak_job_commit_bytes=peak_memory())
    output = ROOT / 'results/dominating-set-lean.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'{len(axioms)} declarations checked. Replay {checked}. Peak {report["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
