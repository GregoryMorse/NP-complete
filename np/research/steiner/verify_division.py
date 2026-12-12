"""Audit the single-element witness product and replay every small edge mask."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.formal.check_csp_routes import accepted, layout, render
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.graph_deletion.lean_replay import AXIOMS
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local

from .compact import compact_exact_to_steiner
from .division import single_element_to_steiner


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.SingleElementFibers.' + name for name in (
    'accepts_iff', 'tagRows_length', 'productTags', 'reduction', 'strict_factor',
    'one_bit_fields', 'zero_budget_impossible',
))


def replay(observed):
    seen = []
    stats = dict(profiles=0, zero_profiles=0, strict_profiles=0, unit_profiles=0,
                 target_words=0, tagged_pairs=0, payload_savings=0)
    for t in range(6):
        for mask in range(1 << t):
            source = ExactCover(1, tuple((0,) if mask & (1 << i) else () for i in range(t)))
            built = single_element_to_steiner(source)
            target = built.target
            factor = count_factor(built)
            assert factor == 1 << max(0, mask.bit_count() - 1)
            assert target.weight_bits == target.budget_bits == target.budget == 1
            words = set(accepted(source))
            models = set(accepted(target))
            reference = compact_exact_to_steiner(source)
            assert set(accepted(reference.target)) == {reference.encode(w) for w in words}
            assert reference.target.parameters['integer_payload_bits'] - target.parameters['integer_payload_bits'] == 1
            pairs, images = [], set()
            for word in words:
                for tag in range(factor):
                    image = encode_with_tag(built, word, tag)
                    original, recovered = decode_with_tag(built, image)
                    assert (original, recovered) == (word, tag)
                    assert image not in images
                    images.add(image)
                    pairs.append([render(source, word), tag, render(target, image),
                                  render(source, original), recovered])
            assert models == images and recover_count(built, len(models)) == len(words)
            assert bool(words) == bool(models)
            if words and factor > 1:
                assert len(models) > len(words)
            assert all(encode_with_tag(built, *decode_with_tag(built, w)) == w for w in models)
            keys = ('n_v', 'm_e', 'r', 'B', 'b_w', 'b_B', 'integer_payload_bits', 'witness_bits')
            packet = {key: target.parameters[key] for key in keys}
            packet.update(edges=list(map(list, target.graph.edges)), weights=list(target.weights),
                          terminals=list(target.terminals))
            seen.append(dict(source=layout(source), target=packet, factor=factor, pairs=sorted(pairs)))
            stats['profiles'] += 1
            stats['zero_profiles'] += not words
            stats['strict_profiles'] += factor > 1
            stats['unit_profiles'] += factor == 1
            stats['target_words'] += 1 << len(target.weights)
            stats['tagged_pairs'] += len(pairs)
            stats['payload_savings'] += 1
    for u in (0, 2):
        try:
            single_element_to_steiner(ExactCover(u, ()))
        except ValueError:
            continue
        raise AssertionError('The single-element adapter accepted a different universe size')
    strict_equal(seen, observed)
    return stats | {'rejected_universe_sizes': [0, 2]}


def main():
    memory = limit_memory(1450)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    closure = local_proof_closure(('SingleElementProbes',), (HERE, formal, formal / 'vendor/palomar'))
    relevant = {path for _, path in closure} | {pin, Path(__file__), HERE / 'division.py', HERE / 'compact.py'}
    relevant.update(ROOT / path for path in ('transforms/steiner.py', 'families/steiner.py', 'graphs.py',
                                             'classic.py', 'reductions.py', 'formal/check_csp_routes.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in sorted(relevant)}

    before = hashes()
    cache = audited_library(ROOT, closure, before)
    assert cache, 'The checked Lean library is needed for the single-element Steiner replay.'
    with TemporaryDirectory(prefix='steiner-division-', dir=ROOT / 'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, cache[0]))))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=cwd,
                                 env=env, encoding='utf-8', capture_output=True, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        build_local(lean, ROOT, work, closure)
        audit = 'import SingleElementProbes\n' + ''.join(f'#print axioms {name}\n' for name in THEOREMS)
        (work / 'Audit.lean').write_text(audit, encoding='utf-8')
        axioms = {name: sorted(t.strip() for t in items.split(',') if t.strip())
                  for name, items in AXIOMS.findall(lean(work, 'Audit.lean'))}
        assert set(axioms) == set(THEOREMS) and all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'}
                                                     for a in axioms.values())
        runner = ('import SingleElementProbes\n'
                  'def main : IO Unit := do\n'
                  '  for row in NPFormal.SingleElementProbes.profiles do\n'
                  '    IO.println row.compress\n')
        (work / 'Replay.lean').write_text(runner, encoding='utf-8')
        profiles = [json.loads(row) for row in lean(work, '--run', 'Replay.lean').splitlines()]
        for row in profiles:
            row['pairs'].sort()
        checks = replay(profiles)
    assert before == hashes() and audited_library(ROOT, closure, before)
    report = dict(successful=True, toolchain=version, audited_declarations=axioms, replay=checks,
                  sha256=before, memory=memory, peak_job_commit_bytes=peak_memory())
    output = ROOT / 'results/steiner-division-lean.json'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(checks, flush=True)


if __name__ == '__main__':
    main()
