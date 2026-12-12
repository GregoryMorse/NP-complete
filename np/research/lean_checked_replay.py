"""Build focused route declarations and replay their Lean probes."""

from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local


@contextmanager
def checked_build(root, *, modules, local_roots, inputs, receipts, namespace, generated, declarations):
    """Pin the source closure, rebuild local modules, and check exported axioms."""
    formal = root / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    closure = local_proof_closure(modules, (*local_roots, formal, formal / 'vendor/palomar'))
    paths = {path for _, path in closure} | {pin, Path(__file__), *(root / name for name in inputs)}
    inherited = {}
    for name in receipts:
        prior = root / name
        report = json.loads(prior.read_text(encoding='utf-8'))
        assert report['successful'] and report['sha256']
        paths.add(prior)
        for path, digest in report['sha256'].items():
            paths.add(root / path)
            assert inherited.setdefault(path, digest) == digest, path

    def hashes():
        return {p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}

    initial = hashes()
    assert all(initial[p] == digest for p, digest in inherited.items()), 'Stale dependency evidence'
    cache = audited_library(root, closure, initial)
    assert cache, 'The checked Lean library is needed for the focused replay.'
    assert not FORBIDDEN.search(generated)
    with TemporaryDirectory(prefix='checked-lean-', dir=root / 'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, cache[0]))))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=cwd,
                                 env=env, encoding='utf-8', capture_output=True, timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        build_local(lean, root, work, closure)
        (work / f'{namespace}.lean').write_text(generated, encoding='utf-8')
        lean(work, '-o', f'{namespace}.olean', f'{namespace}.lean')
        audit = f'import {namespace}\n' + ''.join(f'#print axioms {name}\n' for name in declarations)
        (work / 'Audit.lean').write_text(audit, encoding='utf-8')
        axioms = {name: sorted(t.strip() for t in items.split(',') if t.strip())
                  for name, items in AXIOMS.findall(lean(work, 'Audit.lean'))}
        assert set(axioms) == set(declarations)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())

        def replay(prelude, calls, batch):
            fixture = work / 'Replay.lean'
            records = []
            for start in range(0, len(calls), batch):
                group = calls[start:start + batch]
                print('Replaying ' + ', '.join(call.split('"')[1] if '"' in call else call.strip()
                                               for call in group), flush=True)
                fixture.write_text(prelude + '\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                                   + '\n'.join(group) + '\n', encoding='utf-8')
                records.extend(json.loads(row) for row in lean(work, '--run', fixture.name).splitlines())
            return records

        yield replay, dict(toolchain=version, audited_declarations=axioms, sha256=initial)
    assert initial == hashes() and audited_library(root, closure, initial)
