"""Audit the signed interval ILP compiler and its sparse Exact Cover adapter."""

from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.encodings.rank_encodings import one_constraint_multiple, ranked_ilp
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.laminar_rank import analyze, decision_target
from np.research.exact_cover_columns.replay_ranked_portfolio import word_mask
from np.research.exact_cover_columns.verify_count21_cnf import ROOT, SOURCES, TRUSTED_AXIOMS
from np.research.exact_cover_columns.verify_laminar_rank import MODULES as SOURCE_MODULES


MODULES = (*SOURCE_MODULES, 'OrdinalBits', 'RankedCNF', 'LaminarCNFRoute', 'DisjointCNF',
           'RankedProductCNF', 'CountRecoverySearch', 'ILPActiveColumns', 'RankedILPWords',
           'RankedILPActive', 'ILPFreePrefix', 'RankedILPInterval', 'RankedILPFields',
           'RankedILPMinimum', 'LaminarILPInterval')
FIXTURE = SOURCES / 'RankedILPFixtures.lean'
DIMENSIONS = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits')


def data(target):
    p = target.parameters
    return dict(coefficients=[list(row) for row in target.matrix], rhs=list(target.rhs),
                size=[p[name] for name in DIMENSIONS])


def word_of(mask, n):
    return tuple(bool(mask & (1 << i)) for i in range(n))


def signed_accepts(target, word):
    return all(sum(coefficient for coefficient, bit in zip(row, word, strict=True) if bit) <= bound
               for row, bound in zip(target.matrix, target.rhs, strict=True))


def size_formula(count):
    if not count:
        return [0, 1, 0, 1, 1, 1]
    free = (count & -count).bit_length() - 1
    odd = count >> free
    active = (odd - 1).bit_length()
    n, m = free + active, int(odd > 1)
    bits = active if odd & (odd + 1) else 1
    return [n, m, active, bits, 1, n * m * bits + m]


def intervals():
    for count in range(129):
        yield count, None
    yield 1 << 150, [0, 1, 1 << 149, (1 << 150) - 1]
    yield ((1 << 80) + 3) << 150, [0, 1, 1 << 150, 1 << 230, (1 << 231) - 1]
    yield ((1 << 80) - 1) << 150, [0, 1, 1 << 150, 1 << 229, (1 << 230) - 1]


def cover_cases():
    yield 0, (), 0
    yield 1, (), 0
    yield 2, ((0,), (0, 1), (1,)), 0
    yield 3, ((0, 2), (1, 2)), 0
    yield 2, ((0, 1), (1,), (), (0, 1)), 0
    yield 2, ((0,),) * 3 + ((1,),) * 7, 3
    yield (1 << 512) + 1, ((0,), (1,), ()), 0


def replay_covers(lines):
    checked = dict(cover_profiles=0, cover_exact_round_trips=0, cover_tagged_round_trips=0)
    for elements, rows, factor in cover_cases():
        instance = ExactCover(elements, rows)
        plan = analyze(instance)
        actual = json.loads(next(lines))
        checked['cover_profiles'] += 1
        if plan is None:
            assert actual == dict(target=None, decision=None, witnesses=[], tags=[])
            continue
        encoding = ranked_ilp(plan.count)
        assert actual['target'] == data(encoding.target)
        assert actual['decision'] == data(decision_target(plan, ilp=True))
        exact, tagged = [], []
        recovery = one_constraint_multiple(plan.count, 6, ilp=True) if factor else None
        if factor:
            assert recovery.divisor == factor
        for r in range(plan.count):
            source = plan.unrank(r)
            assert instance.accepts(source)
            model = encoding.encode(r)
            recovered, _ = encoding.decode(model)
            exact.append([r, word_mask(source), word_mask(model), word_mask(plan.unrank(recovered))])
            for s in range(factor):
                model = recovery.encode(r, s)
                recovered, tag = recovery.decode(model)
                tagged.append([r, s, word_mask(model), word_mask(plan.unrank(recovered)), tag])
        assert actual['witnesses'] == exact and actual['tags'] == tagged
        checked['cover_exact_round_trips'] += len(exact)
        checked['cover_tagged_round_trips'] += len(tagged)
    return checked


def replay(output):
    lines = iter(output.splitlines())
    checked = dict(complete_intervals=0, wide_intervals=0, complete_worlds=0, sampled_worlds=0,
                   exact_round_trips=0, sampled_ranks=0, tagged_layouts=0, tagged_round_trips=0)
    for count, samples in intervals():
        actual = json.loads(next(lines))
        encoding = ranked_ilp(count)
        target = encoding.target
        assert actual['target'] == data(target) and actual['target']['size'] == size_formula(count)
        masks = range(1 << target.nvars) if samples is None else samples
        expected = []
        for mask in masks:
            word = word_of(mask, target.nvars)
            assert target.accepts(word) == signed_accepts(target, word)
            if target.accepts(word):
                rank, tag = encoding.decode(word)
                assert tag == 0 and encoding.encode(rank) == word
                expected.append([mask, rank, word_mask(encoding.encode(rank))])
                checked['exact_round_trips'] += 1
            else:
                expected.append([mask])
        assert actual['worlds'] == expected
        if samples is None:
            assert {row[1] for row in expected if len(row) == 3} == set(range(count))
            checked['complete_intervals'] += 1
            checked['complete_worlds'] += len(masks)
            assert actual['ranks'] == []
        else:
            checked['wide_intervals'] += 1
            checked['sampled_worlds'] += len(masks)
            ranks = []
            for rank in (0, 1, count // 2, count - 1):
                word = encoding.encode(rank)
                decoded, tag = encoding.decode(word)
                assert decoded == rank and tag == 0 and signed_accepts(target, word)
                ranks.append([rank, word_mask(word), decoded])
            assert actual['ranks'] == ranks
            checked['sampled_ranks'] += len(ranks)
    for count, factor in ((21, 3), (10, 3), (3, 2), (5, 1)):
        encoding = replace(ranked_ilp(count * factor), source_count=count, divisor=factor)
        if count in (21, 10):
            assert encoding == one_constraint_multiple(count, 6, ilp=True)
        actual = json.loads(next(lines))
        assert actual['target'] == data(encoding.target)
        expected = []
        for rank in range(count):
            for tag in range(factor):
                word = encoding.encode(rank, tag)
                src, s = encoding.decode(word)
                assert (src, s) == (rank, tag)
                expected.append([rank, tag, word_mask(word), src, s])
        assert actual['witnesses'] == expected
        checked['tagged_layouts'] += 1
        checked['tagged_round_trips'] += len(expected)
    checked.update(replay_covers(lines))
    assert next(lines, None) is None
    return checked


def proof_paths(names):
    """Order transitive research imports before their users."""
    roots = (SOURCES, ROOT / 'research' / 'graph_deletion')
    ordered = {}

    def visit(name):
        if name in ordered:
            return
        path = next((base / f'{name}.lean' for base in roots if (base / f'{name}.lean').is_file()), None)
        if path is None:
            if '.' in name or name in {'Init', 'Lean', 'Mathlib', 'Std'}:
                # The pinned workspace library supplies qualified imports.
                return
            raise FileNotFoundError(f'No research proof module {name}')
        source = path.read_text(encoding='utf-8')
        for dependency in re.findall(r'^import (\S+)', source, re.M):
            visit(dependency)
        ordered[name] = path

    for name in names:
        visit(name)
    return list(ordered.values())


def verify(*, names, fixture, output, replay_fn, tracked_extra=()):
    limit_memory(1140)
    formal = ROOT / 'formal'
    pin = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    toolchain = pin.replace('/', '--').replace(':', '---')
    executable = elan / 'toolchains' / toolchain / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    paths = proof_paths(names)
    tracked = [*paths, fixture, Path(__file__), formal / 'lean-toolchain', SOURCES.parent / 'laminar_rank.py',
               SOURCES.parent / 'replay_ranked_portfolio.py', ROOT / 'encodings/rank_encodings.py',
               ROOT / 'encodings/cover_incidence.py', ROOT / 'classic.py', *tracked_extra]

    def hashes():
        return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}

    inputs = hashes()
    scratch_root = ROOT / 'tmp'
    scratch_root.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='ranked-ilp-', dir=scratch_root) as directory:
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
            declarations.extend(f'{namespace}.{name}' for name in re.findall(
                r'^(?:abbrev|def|structure|inductive|theorem) ([^\s{:]+)', source, re.M))
        audit = scratch / 'RankedILPAudit.lean'
        audit.write_text(''.join(f'import {p.stem}\n' for p in paths) +
                         ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        checks = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                            lean(audit.name))
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in checks}
        assert len(declarations) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(used) <= TRUSTED_AXIOMS for used in axioms.values())
        (scratch / fixture.name).write_bytes(fixture.read_bytes())
        replayed = replay_fn(lean('--run', fixture.name))

    assert hashes() == inputs
    receipt = {'successful': True, 'toolchain': pin, 'target_replay': replayed, 'audited_declarations': axioms,
               'sha256': inputs, 'peak_job_commit_bytes': peak_memory()}
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Signed ILP replay {replayed}.')


def main():
    verify(names=MODULES, fixture=FIXTURE, output=ROOT / 'results/exact-cover-ranked-ilp-lean.json',
           replay_fn=replay)


if __name__ == '__main__':
    main()
