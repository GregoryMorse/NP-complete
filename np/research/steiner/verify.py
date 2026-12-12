"""Rebuild checked Steiner route proofs and compare complete small inventories."""

from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.formal.check_csp_routes import accepted, normalize, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.maxsat.verify import packet as prefix_packet, samples as prefix_samples
from np.research.set_cover_ilp.verify import rows
from np.routing import build_route, route_registry
from np.transforms.steiner import exact_to_steiner

from .compact import compact_exact_to_steiner, reweight
from .routes import IMPORTS, NAMESPACE, PRIMITIVE, PROBE_IMPORTS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.SteinerBridge.' + name for name in (
    'encode_accepts', 'decode_accepts', 'registered', 'compact', 'edge_count', 'maxWeight_fits',
))
BOUNDS = tuple('NPFormal.SteinerBridge.' + name for name in (
    'field_minimum', 'parameter_dominance', 'smaller_penalty_extra_witness',
))
DIRECT = (
    (0, ()), (0, ((), ())), (1, ()), (1, ((0,), (0,), ())),
    (2, ((0,), (1,), (0, 1))), (3, ((0, 1), (0, 2), (1, 2))),
    (3, ((0, 1, 2),)), (1, ((0,),)), (2, ((0,), (1,), ())),
)


def expected(identifier, source, steps, entry=None):
    if identifier == 'steiner-compact':
        built = compact_exact_to_steiner(source)
    elif entry is not None:
        built = build_reduction(identifier, source)
        params = evaluate_formula(formula_spec(entry), entry, source)
        assert params == predict_parameters(entry, source) == built.target.parameters
    else:
        built = build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    assert target.graph.directed is False
    keys = ('n_v', 'm_e', 'r', 'B', 'b_w', 'b_B', 'integer_payload_bits', 'witness_bits')
    packet = {key: target.parameters[key] for key in keys}
    packet.update(edges=list(map(list, target.graph.edges)), weights=list(target.weights),
                  terminals=list(target.terminals))
    forward = rows(source, target, built.encode, built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target, source, built.decode, built.encode) if complete else []
    if complete:
        assert sorted([image, word, image] for word, image, _ in forward) == reverse
    return dict(route=identifier, source=prefix_packet(source), target=packet, factors=[1] * len(steps),
                source_worlds=world_count(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=forward, reverse=reverse)


def exhaustive():
    cases = []
    for u in range(4):
        subsets = [tuple(e for e in range(u) if mask & (1 << e)) for mask in range(1 << u)]
        for n in range(4 if u < 3 else 3):
            cases.extend(ExactCover(u, tape) for tape in product(subsets, repeat=n))
    stats = dict(profiles=len(cases), source_words=0, target_words=0, zero_counts=0,
                 smaller_payloads=0, positive_weak_penalty_gaps=0)
    for source in cases:
        baseline = exact_to_steiner(source)
        smaller = compact_exact_to_steiner(source)
        ordinary = set(accepted(source))
        target_words = set(accepted(baseline.target))
        assert target_words == set(accepted(smaller.target))
        assert target_words == {smaller.encode(w) for w in ordinary}
        assert {smaller.decode(w) for w in target_words} == ordinary
        assert len(target_words) == len(ordinary)
        stats['source_words'] += world_count(source)
        stats['target_words'] += 2 * world_count(baseline.target)
        stats['zero_counts'] += not ordinary
        old = baseline.target.parameters['integer_payload_bits']
        new = smaller.target.parameters['integer_payload_bits']
        assert new <= old
        stats['smaller_payloads'] += new < old

    for u in range(1, 6):
        source = ExactCover(u, ((0,), tuple(range(u))))
        built = exact_to_steiner(source)
        images = {built.encode(w) for w in accepted(source)}
        for c in range(u):
            extra = set(accepted(reweight(built.target, u, c)))
            assert images and extra > images
            stats['positive_weak_penalty_gaps'] += 1
    impossible = ExactCover(3, ((0, 1), (0, 2)))
    assert not list(accepted(impossible))
    assert list(accepted(reweight(exact_to_steiner(impossible).target, 3, 1)))
    assert stats['smaller_payloads'] > 0
    return stats | {'weak_penalty_decision_counterexample': {'u': 3, 'penalty': 1}}


def main():
    memory = limit_memory(1450)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    research = ROOT / 'research'
    closure = local_proof_closure((*IMPORTS, *PROBE_IMPORTS), (
        HERE, research / 'cuts', research / 'quadratic', research / 'pseudo_boolean',
        research / 'set_cover_ilp', research / 'dominating_set', research / 'graph_deletion',
        formal, formal / 'vendor/palomar',
    ))
    files = {path for _, path in closure} | {pin, Path(__file__), HERE / 'routes.py', HERE / 'compact.py'}
    files.update(ROOT / path for path in ('transforms/steiner.py', 'families/steiner.py', 'graphs.py', 'classic.py'))
    inherited = {}
    for path in ('cut-routes-lean.json', 'quadratic-routes-lean.json', 'maxsat-routes-lean.json'):
        prior = ROOT / 'results' / path
        report = json.loads(prior.read_text(encoding='utf-8'))
        assert report['successful'] and report['sha256']
        files.add(prior)
        for name, digest in report['sha256'].items():
            files.add(ROOT / name)
            assert inherited.setdefault(name, digest) == digest, name

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    assert all(before[path] == old for path, old in inherited.items()), 'Stale inherited prefix evidence'
    cache = audited_library(ROOT, closure, before)
    assert cache, 'The checked Lean library is needed for the Steiner replay.'
    data, catalogue = registry(), route_registry()
    module, (imports, setup, calls), declarations, ids = generate(data, catalogue)
    routes = selected(catalogue)
    names = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                 for suffix in ('', '_factor', '_witnesses'))]
    assert not FORBIDDEN.search(module)
    with TemporaryDirectory(prefix='steiner-', dir=ROOT / 'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, cache[0]))))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=cwd,
                                 env=env, encoding='utf-8', capture_output=True, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        build_local(lean, ROOT, work, closure)
        (work / f'{NAMESPACE}.lean').write_text(module, encoding='utf-8')
        lean(work, '-o', f'{NAMESPACE}.olean', f'{NAMESPACE}.lean')
        audit = f'import {NAMESPACE}\n' + ''.join(f'#print axioms {name}\n' for name in names)
        (work / 'Audit.lean').write_text(audit, encoding='utf-8')
        axioms = {name: sorted(t.strip() for t in items.split(',') if t.strip())
                  for name, items in AXIOMS.findall(lean(work, 'Audit.lean'))}
        assert set(axioms) == set(names) and all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'}
                                                  for a in axioms.values())

        fixture = work / 'SteinerFixtures.lean'
        observed = []
        for begin in range(0, len(calls), 4):
            group = calls[begin:begin + 4]
            print('Replaying ' + ', '.join(call.split('"')[1] for call in group), flush=True)
            fixture.write_text(imports + '\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                               + '\n'.join([*setup, *group]) + '\n', encoding='utf-8')
            observed.extend(normalize(json.loads(row)) for row in lean(work, '--run', fixture.name).splitlines())
        reference = [expected(r['id'], p, r['steps']) for r in routes for p in prefix_samples(r['source'])]
        entry = next(row for row in data['implementations'] if row['id'] == PRIMITIVE)
        direct = [expected(PRIMITIVE, ExactCover(u, tape), (PRIMITIVE,), entry) for u, tape in DIRECT]
        compact = [expected('steiner-compact', ExactCover(u, tape), ('steiner-compact',)) for u, tape in DIRECT]
        reference.extend([*direct, *compact])
        for row, model in zip(observed, reference, strict=True):
            try:
                strict_equal(row, model)
            except AssertionError as mismatch:
                different = [key for key in model if row.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        checks = dict(profiles=len(reference), direct_profiles=len(direct), compact_profiles=len(compact),
                      completed_targets=sum(r['complete'] for r in reference),
                      forward_pairs=sum(len(r['forward']) for r in reference), exhaustive=exhaustive())
    assert before == hashes() and audited_library(ROOT, closure, before)
    report = dict(successful=True, toolchain=version, audited_declarations=axioms, routes=ids,
                  route_steps={r['id']: r['steps'] for r in routes}, replay=checks, sha256=before,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    output = ROOT / 'results/steiner-routes-lean.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(checks, flush=True)


if __name__ == '__main__':
    main()
