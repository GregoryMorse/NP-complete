"""Audit the Lean source ranker and compare its complete small source inventories."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.laminar_rank import analyze
from np.research.exact_cover_columns.verify_count21_cnf import ROOT, SOURCES, TRUSTED_AXIOMS


MODULES = (
    'LaminarSupports', 'LaminarGreedy', 'LaminarRadix', 'LaminarAnalyze',
    'LaminarSlots', 'LaminarRank', 'LaminarSparseRank',
)
FIXTURES = SOURCES / 'LaminarRankFixtures.lean'
LARGE_SAMPLES = (0, 1, (1 << 149) + 3, (1 << 150) - 1)


def cases():
    for elements in range(4):
        for rows in range(5):
            for mask in range(1 << (elements * rows)):
                incidence = tuple(tuple(j for j in range(elements) if mask & (1 << (i * elements + j)))
                                  for i in range(rows))
                yield ExactCover(elements, incidence), None
    yield ExactCover(2, ((0,),) * 3 + ((1,),) * 7), None
    yield ExactCover((1 << 512) + 1, ((0,), (1,), ())), None
    yield ExactCover(0, ((),) * 150), LARGE_SAMPLES


def row_mask(indices):
    return sum(1 << i for i in indices)


def word_mask(word):
    return row_mask(i for i, bit in enumerate(word) if bit)


def unpack(mask, rows):
    return tuple(bool(mask & (1 << i)) for i in range(rows))


def replay(output):
    checked = Counter()
    for (instance, samples), line in zip(cases(), output.splitlines(), strict=True):
        actual = json.loads(line)
        plan = analyze(instance)
        checked['instances'] += 1
        if plan is None:
            assert actual == {'status': 'crossing'}
            checked['crossing'] += 1
            continue
        models = None
        if samples is None:
            worlds = range(1 << len(instance.sets))
            models = {word for word in worlds if instance.accepts(unpack(word, len(instance.sets)))}
            checked['source_worlds'] += len(worlds)
        if not plan.feasible:
            assert actual == {'status': 'infeasible'} and models == set()
            checked['infeasible'] += 1
            continue
        assert actual['status'] == 'ranked'
        assert actual['blocks'] == [row_mask(block) for block in plan.blocks]
        assert actual['free'] == row_mask(plan.free) and actual['fixed_zero'] == row_mask(plan.fixed_zero)
        assert actual['count'] == plan.count
        expected = []
        for rank in range(plan.count) if samples is None else samples:
            word = plan.unrank(rank)
            assert instance.accepts(word)
            expected.append([rank, word_mask(word), plan.rank(word)])
        assert actual['witnesses'] == expected
        if samples is None:
            assert {word for _, word, _ in actual['witnesses']} == models
            assert len(models) == plan.count
        checked['ranked'] += 1
        checked['rank_round_trips'] += len(expected)
    return dict(checked)


def main():
    limit_memory(1140)
    formal = ROOT / 'formal'
    pin = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    toolchain = pin.replace('/', '--').replace(':', '---')
    executable = elan / 'toolchains' / toolchain / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    paths = [SOURCES / f'{name}.lean' for name in MODULES]
    tracked = [*paths, FIXTURES, Path(__file__), formal / 'lean-toolchain',
               SOURCES.parent / 'laminar_rank.py', ROOT / 'encodings/cover_incidence.py']

    def hashes():
        return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in tracked}

    inputs = hashes()
    scratch_root = ROOT / 'tmp'
    scratch_root.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='laminar-source-', dir=scratch_root) as directory:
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
            (scratch / path.name).write_text(source, encoding='utf-8')
            print('Build', path.stem, flush=True)
            lean('-o', f'{path.stem}.olean', path.name)
            namespace = re.search(r'^namespace (\S+)', source, re.M)[1]
            declarations.extend(f'{namespace}.{name}' for name in
                                re.findall(r'^(?:abbrev|def|structure|inductive|theorem) ([^\s{:]+)', source, re.M))
        audit = scratch / 'LaminarSourceAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name in MODULES) +
                         ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        output = lean(audit.name)
        checks = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in checks}
        assert len(declarations) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(used) <= TRUSTED_AXIOMS for used in axioms.values())
        (scratch / FIXTURES.name).write_bytes(FIXTURES.read_bytes())
        replayed = replay(lean('--run', FIXTURES.name))

    assert hashes() == inputs
    receipt = {'successful': True, 'toolchain': pin, 'source_replay': replayed, 'audited_declarations': axioms,
               'sha256': inputs, 'peak_job_commit_bytes': peak_memory()}
    output = ROOT / 'results/exact-cover-laminar-source-lean.json'
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'{len(axioms)} declarations checked. Source replay {replayed}.')


if __name__ == '__main__':
    main()
