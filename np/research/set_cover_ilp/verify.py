"""Rebuild and replay the typed bounded-set reductions and their route compositions."""

from copy import deepcopy
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.formal.check_cover_routes import samples as base_samples
from np.formal.check_csp_routes import accepted, layout, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.routing import build_route, route_registry
from np.set_cover import BoundedSetSystem

from .routes import DOMAINS, IMPORTS, NAMESPACE, PRIMARY, PRIMITIVE_THEOREMS, PROBE_IMPORTS, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAMPLES = (
    (0, (), 0), (0, ((), ()), 1), (1, (), 0), (1, ((0,), (0,), ()), 2),
    (2, ((0,), (1,), (0, 1)), 2), (3, ((0, 1), (0, 2), (1, 2)), 2),
    (1, ((0,),), -(2**127)), (0, (), 2**127), (3, ((0, 2), (), (1,)), 0),
    (0, ((), (), ()), 0), (3, (), 0), (1, ((0,), (0,), ()), 3),
)


def samples(domain, direct):
    if domain in DOMAINS:
        profiles = SAMPLES if direct else SAMPLES[:6]
        return (BoundedSetSystem(n, rows, bound, domain) for n, rows, bound in profiles)
    return base_samples(domain)


def packet(instance):
    if isinstance(instance, BoundedSetSystem):
        return dict(universe=instance.universe, bound=instance.threshold,
                    sets=[list(row) for row in instance.sets])
    return layout(instance)


def rows(source, target, encode, decode):
    result = []
    for word in accepted(source):
        image = encode(word)
        restored = decode(image)
        assert target.accepts(image) and restored == word
        result.append([render(source, word), render(target, image), render(source, restored)])
    return sorted(result)


def expected(identifier, source, steps, direct=None):
    built = build_reduction(identifier, source) if direct else build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    if direct is not None:
        parameters = evaluate_formula(formula_spec(direct), direct, source)
        assert parameters == predict_parameters(direct, source)
        assert all(target.parameters[key] == value for key, value in parameters.items())
    forward = rows(source, target, built.encode, built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target, source, built.decode, built.encode) if complete else []
    if complete:
        assert sorted([image, word, image] for word, image, _ in forward) == reverse
    return dict(route=identifier, source=packet(source), target=packet(target), factors=[1]*len(steps),
                source_worlds=world_count(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=forward, reverse=reverse)


def replay(observed, routes, data):
    entries = {entry['id']: entry for entry in data['implementations']}
    reference = [expected(row['id'], source, row['steps'])
                 for row in routes for source in samples(row['source'], direct=False)]
    direct_reference = [expected(key, source, [key], entries[key])
                        for key, (domain, *_) in STEPS.items() for source in samples(domain, direct=True)]
    actual = [normalize(json.loads(line)) for line in observed]
    reference.extend(direct_reference)
    strict_equal(actual, reference)
    positive = next(i for i, row in enumerate(actual) if row['forward'])
    forged = deepcopy(actual[positive])
    forged['factors'][0] = 2
    try:
        strict_equal(forged, reference[positive])
    except AssertionError:
        pass
    else:
        raise AssertionError('Changed recovery factor was accepted')
    saved_rows = 0
    shrinking = 0
    guarded = Counter()
    for row in direct_reference:
        if not row['route'].startswith('SC02'):
            continue
        src = row['source']
        coverage = row['route'] == 'SC02-set-cover'
        obligations = src['universe'] if coverage else len(src['sets'])
        source_n = len(src['sets']) if coverage else src['universe']
        target = row['target']
        savings = obligations + 1 - len(target['matrix'])
        assert savings >= 0
        shrinking += savings > 0
        saved_rows += savings
        if target['rhs'] == [-1] and target['n'] == 0:
            guarded['constant_false'] += 1
        elif src['bound'] == 0:
            guarded['constant_true'] += 1
        elif src['bound'] >= source_n:
            guarded['vacuous_budget'] += 1
        else:
            guarded['active_budget'] += 1
    return dict(routes=len(routes), direct_primitives=len(STEPS), profiles=len(actual),
                direct_profiles=len(direct_reference), complete_profiles=sum(r['complete'] for r in actual),
                source_worlds=sum(r['source_worlds'] for r in actual),
                target_worlds=sum(r['target_worlds'] for r in actual),
                forward_pairs=sum(len(r['forward']) for r in actual),
                reverse_pairs=sum(len(r['reverse']) for r in actual), rejected_corruptions=1,
                shrinking_ilp_profiles=shrinking, saved_ilp_rows=saved_rows, budget_cases=dict(guarded))


def main():
    memory = limit_memory(1200)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    closure = local_proof_closure(IMPORTS + PROBE_IMPORTS, (HERE, formal, formal / 'vendor/palomar'))
    tracked = tuple(p for _, p in closure) + (pin, HERE / 'routes.py', Path(__file__))
    tracked += tuple(ROOT / path for path in (
        'reductions.json', 'routes.json', 'routing.py', 'reductions.py', 'registry.py', 'formulas.py',
        'set_cover.py', 'set_sizes.py', 'classic.py', 'classic_sizes.py', 'model.py', 'graphs.py',
        'transforms/numeric.py', 'transforms/ilp_cnf.py', 'transforms/graph_maps.py',
        'transforms/constraints.py', 'transforms/set_matching.py', 'families/csp.py',
        'families/set_matching.py', 'families/numeric.py', 'families/graph_maps.py',
        'encodings/ilp_polarity.py', 'encodings/subset_sum.py', 'encodings/partition_forward.py',
        'optimality/memory.py', 'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
        'research/lean_route_build.py',
        'formal/check_cover_routes.py', 'formal/check_csp_routes.py', 'formal/check_numeric_routes.py',
        'formal/check_subset_destinations.py', 'formal/check_csp_graph_maps.py', 'formal/check_numeric_ilp.py',
    )) + tuple(formal.glob('generate_*.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    before = hashes()
    reuse = audited_library(ROOT, closure, before)
    data = registry()
    catalogue = route_registry()
    module, runner, route_names, route_ids = generate(data, catalogue)
    assert not any(FORBIDDEN.search(part) for part in (module, runner))
    names = list(PRIMITIVE_THEOREMS)
    for primary in PRIMARY:
        source = (HERE / f'{primary}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), primary
        names.extend(f'NPFormal.{primary}.{name}' for name in DECLARATIONS.findall(source))
    names = list(dict.fromkeys(names))
    names.extend(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in route_names
                 for suffix in ('', '_factor', '_witnesses'))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='set-cover-proof-', dir=scratch) as temporary:
        work = Path(temporary)
        roots = (work, reuse[0]) if reuse else (work,)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=cwd,
                                 env=env, capture_output=True,
                                 text=True, encoding='utf-8', timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        if reuse:
            build_local(lean, ROOT, work, closure)
        else:
            print(f'Building {len(closure)} Lean source modules', flush=True)
            compile_proof_closure(executable, work, closure)
        root_module = work / f'{NAMESPACE}.lean'
        root_module.write_text(module, encoding='utf-8')
        lean(work, '-o', str(root_module.with_suffix('.olean')), root_module.name)
        audit = work / 'SetCoverAudit.lean'
        audit.write_text(f'import {NAMESPACE}\n'
                         + ''.join(f'#print axioms {name}\n' for name in names), encoding='utf-8')
        proofs = AXIOMS.findall(lean(work, audit.name))
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in proofs}
        assert len(proofs) == len(axioms) == len(names) and set(axioms) == set(names)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())

        main_def = 'def main : IO Unit := do\n'
        imports, calls = runner.split(main_def, 1)
        lines = calls.splitlines()
        observed = []
        fixture = work / 'SetCoverRouteFixtures.lean'
        for offset in range(0, len(lines), 6):
            print(f'Replaying route and primitive fixtures {offset + 1}–{min(offset + 6, len(lines))}', flush=True)
            fixture.write_text(imports + main_def + '\n'.join(lines[offset:offset+6]) + '\n', encoding='utf-8')
            observed.extend(lean(work, '--run', fixture.name).splitlines())
        checked = replay(observed, selected(catalogue), data)
    assert before == hashes()
    assert not reuse or audited_library(ROOT, closure, before) is not None
    report = dict(successful=True, toolchain=version, sha256=before, audited_declarations=axioms,
                  cached_library_audit_sha256=reuse[1] if reuse else None,
                  routes=route_ids, route_steps={r['id']: r['steps'] for r in selected(catalogue)},
                  replay=checked, memory=memory, peak_job_commit_bytes=peak_memory())
    output = ROOT / 'results/set-cover-ilp-lean.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'{len(axioms)} declarations checked. Replay {checked}. Peak {report["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
