"""Check the laminar projection and count-21 payload proof modules."""

import argparse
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


ROOT = Path(__file__).resolve().parents[2]
SOURCES = Path(__file__).resolve().parent / 'formal'
MODULES = ('LaminarSupports', 'RowCountSpectrum', 'Count21Payload', 'Count21Witnesses')
FRONTIER = ('NarrowRowCounts', 'ILPActiveColumns', 'ILPColumnCompression', 'Count21Frontier', 'Count21ILPOptima')
FIXTURES = SOURCES / 'Count21WordFixtures.lean'
FRONTIER_FIXTURES = SOURCES / 'Count21FrontierFixtures.lean'


def ilp_portfolio():
    source = ExactCover(2, ((0,),) * 3 + ((1,),) * 7)
    plan = analyze(source)
    return {code.target.parameters['integer_payload_bits']: code
            for code in encodings(plan, max_active_width=6, ilp=True)}


def replay_words(output, catalog):
    inventories = json.loads(output)
    assert len(inventories) == 3
    for payload, inventory in zip((12, 16, 7), inventories):
        code = catalog[payload]
        assert len(set(inventory)) == len(inventory) == 21 * code.divisor
        for ordinal, bitcode in enumerate(inventory):
            rank, tag = divmod(ordinal, code.divisor)
            word = tuple(bool(bitcode & (1 << i)) for i in range(code.target.nvars))
            assert code.encode(rank, tag) == word
            assert code.decode(word) == (rank, tag)
    return {'exact_product': len(inventories[0]), 'exact_one_row': len(inventories[1]),
            'strict_division': len(inventories[2]), 'divisor': 3}


def replay_frontier(output, catalog):
    instances = json.loads(output)
    assert len(instances) == len(catalog) == 6
    fields = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits')
    compared = []
    for sizes, rhs, *rows in instances:
        target = catalog[sizes[-1]].target
        assert sizes == [target.parameters[key] for key in fields]
        assert tuple(rhs) == target.rhs
        assert tuple(map(tuple, rows)) == target.matrix
        compared.append(sizes)
    assert {v[-1] for v in compared} == set(catalog)
    return compared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontier', action='store_true', help='include signed field and nonzero bounds')
    args = parser.parse_args()
    limit_memory(1140)
    formal = ROOT / 'formal'
    modules = MODULES + FRONTIER if args.frontier else MODULES
    tracked = [SOURCES / f'{name}.lean' for name in modules] + [FIXTURES, Path(__file__),
               formal / 'lean-toolchain', ROOT / 'encodings/rank_encodings.py',
               SOURCES.parent / 'laminar_rank.py']
    if args.frontier:
        tracked.extend((FRONTIER_FIXTURES, SOURCES.parent / 'check_laminar_rank.py'))

    def hashes():
        return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in tracked}

    inputs = hashes()
    toolchain = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    folder = toolchain.replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    exe = elan / 'toolchains' / folder / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    with TemporaryDirectory(prefix='laminar-lean-', dir=ROOT / 'tmp') as temp:
        scratch = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (scratch, formal / '.lake/build/lib/lean'))))

        def lean(*args):
            result = subprocess.run([str(exe), '-j', '1', *map(str, args)], cwd=scratch, env=env,
                                    capture_output=True, encoding='utf-8', timeout=240)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout

        declarations = []
        for name in modules:
            start = (SOURCES / f'{name}.lean').read_text(encoding='utf-8')
            assert not re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b', start, re.M)
            local = scratch / f'{name}.lean'
            local.write_text(start, encoding='utf-8')
            print('Build', name, flush=True)
            lean('-o', f'{name}.olean', local.name)
            namespace = re.search(r'^namespace (\S+)', start, re.M)[1]
            declarations.extend(f'{namespace}.{d}' for d in
                                re.findall(r'^(?:abbrev|def|theorem) ([^\s{:]+)', start, re.M))
        audit = scratch / 'LaminarAudit.lean'
        audit.write_text(''.join(f'import {m}\n' for m in modules) +
                         ''.join(f'#print axioms {d}\n' for d in declarations), encoding='utf-8')
        result = lean(audit.name)
        matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
        checked = {name: {a.strip() for a in axioms.split(',') if a.strip()} for name, axioms in matches}
        assert len(declarations) == len(checked) and set(declarations) == set(checked)
        assert all(used <= {'propext', 'Classical.choice', 'Quot.sound'} for used in checked.values())
        (scratch / FIXTURES.name).write_bytes(FIXTURES.read_bytes())
        catalog = ilp_portfolio()
        replay = replay_words(lean('--run', FIXTURES.name), catalog)
        receipt = {'successful': True, 'audited_declarations': {
            name: sorted(axioms) for name, axioms in sorted(checked.items())},
            'word_replay': replay, 'sha256': inputs}
        name = 'exact-cover-laminar-lean.json'
        if args.frontier:
            from np.research.exact_cover_columns.check_laminar_rank import (
                check_active_columns, check_short_cutoff_census,
            )

            (scratch / FRONTIER_FIXTURES.name).write_bytes(FRONTIER_FIXTURES.read_bytes())
            receipt['frontier_rows'] = replay_frontier(lean('--run', FRONTIER_FIXTURES.name), catalog)
            receipt['short_cutoff_census'] = check_short_cutoff_census()
            receipt['active_columns_replay'] = check_active_columns()
            name = 'exact-cover-laminar-frontier-lean.json'
        assert inputs == hashes(), 'audit inputs changed during verification'
        receipt['peak_job_commit_bytes'] = peak_memory()
        (ROOT / 'results' / name).write_text(
            json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
        print('Count-21 witness replay', replay, flush=True)
        print('Axiom-checked declarations', len(checked), 'peak bytes', peak_memory(), flush=True)


if __name__ == '__main__':
    main()
