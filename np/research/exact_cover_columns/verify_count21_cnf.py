"""Build and audit the count-21 CNF frontier, then replay its ordinary codecs."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.laminar_rank import analyze, encodings
from np.research.exact_cover_columns.verify_laminar_lean import ROOT, SOURCES


MODULES = (
    'Count21CNFBounds', 'Count21CNFBinary', 'Count21CNFDensity',
    'Count21CNFFrontier', 'Count21CNFWitnesses',
)
FIXTURES = SOURCES / 'Count21CNFFixtures.lean'
VECTORS = ((5, 2, 5, 3), (6, 4, 8, 2), (6, 1, 6, 6))
TRUSTED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def footprint(target):
    sizes = [len(row) for row in target.clauses]
    return target.nvars, len(sizes), sum(sizes), max(sizes, default=0)


def replay(output):
    source = ExactCover(2, ((0,),) * 3 + ((1,),) * 7)
    plan = analyze(source)
    choices = encodings(plan, max_active_width=6)
    catalog = {footprint(code.target): code for code in choices}
    assert set(catalog) == set(VECTORS) and len(choices) == len(VECTORS)
    narrow = encodings(plan, max_active_width=3)
    assert len(narrow) == 2 and {footprint(code.target) for code in narrow} == set(VECTORS[:2])
    decoder = json.JSONDecoder()
    fixtures = []
    remaining = output.lstrip()
    while remaining:
        fixture, end = decoder.raw_decode(remaining)
        fixtures.append(fixture)
        remaining = remaining[end:].lstrip()
    assert len(fixtures) == 2 * len(VECTORS)
    checked = []
    for vector, rows, models in zip(VECTORS, fixtures[::2], fixtures[1::2], strict=True):
        code = catalog[vector]
        assert tuple(map(tuple, rows)) == code.target.clauses
        n = vector[0]
        truth = []
        for mask in range(1 << n):
            bits = tuple(bool(mask & (1 << bit)) for bit in range(n))
            if code.target.accepts(bits):
                truth.append(mask)
        assert models == truth
        assert len(models) == plan.count * code.divisor
        for ordinal, mask in enumerate(models):
            rank, tag = divmod(ordinal, code.divisor)
            word = tuple(bool(mask & (1 << bit)) for bit in range(n))
            assert code.encode(rank, tag) == word
            assert code.decode(word) == (rank, tag)
        checked.append({'size': vector, 'models': len(models), 'divisor': code.divisor, 'worlds': 1 << n})
    return checked


def main():
    limit_memory(1140)
    formal = ROOT / 'formal'
    pin = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / pin.replace('/', '--').replace(':', '---') / 'bin' / (
        'lean.exe' if os.name == 'nt' else 'lean')
    paths = [SOURCES / f'{name}.lean' for name in MODULES]
    tracked = [*paths, FIXTURES, Path(__file__), formal / 'lean-toolchain',
               ROOT / 'encodings/rank_encodings.py', SOURCES.parent / 'laminar_rank.py']

    def hashes():
        return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in tracked}

    inputs = hashes()
    scratch_root = ROOT / 'tmp'
    scratch_root.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='rank21-cnf-', dir=scratch_root) as directory:
        scratch = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (scratch, formal / '.lake/build/lib/lean'))))

        def lean(*args):
            run = subprocess.run([str(executable), '-j', '1', *args], cwd=scratch, env=env,
                                 capture_output=True, encoding='utf-8', timeout=240)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        declarations = []
        for path in paths:
            source = path.read_text(encoding='utf-8')
            assert not re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b', source, re.M)
            print('Build', path.stem, flush=True)
            (scratch / path.name).write_text(source, encoding='utf-8')
            lean('-o', f'{path.stem}.olean', path.name)
            namespace = re.search(r'^namespace (\S+)', source, re.M)[1]
            declarations.extend(f'{namespace}.{name}' for name in
                                re.findall(r'^(?:abbrev|def|structure|theorem) ([^\s{:]+)', source, re.M))
        audit = scratch / 'Count21CNFAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name in MODULES) +
                         ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        output = lean(audit.name)
        checks = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in checks}
        assert len(declarations) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(used) <= TRUSTED_AXIOMS for used in axioms.values())
        (scratch / FIXTURES.name).write_bytes(FIXTURES.read_bytes())
        checked = replay(lean('--run', FIXTURES.name))

    assert hashes() == inputs
    receipt = {'successful': True, 'toolchain': pin, 'frontier': checked, 'audited_declarations': axioms,
               'sha256': inputs, 'peak_job_commit_bytes': peak_memory()}
    output = ROOT / 'results/exact-cover-laminar-cnf-frontier-lean.json'
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'{len(axioms)} declarations and {sum(item["models"] for item in checked)} target witnesses checked')


if __name__ == '__main__':
    main()
