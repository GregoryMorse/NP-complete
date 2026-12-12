"""Audit the finite rank-to-CNF compiler and replay its actual clauses and models."""

from dataclasses import replace
import hashlib
from itertools import combinations, product
import json
from math import prod
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.classic import ExactCover
from np.encodings.rank_encodings import one_constraint_multiple, ranked_cnf
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.research.exact_cover_columns.laminar_rank import analyze, decision_target
from np.research.exact_cover_columns.replay_ranked_portfolio import replay_portfolio
from np.research.exact_cover_columns.verify_count21_cnf import ROOT, SOURCES, TRUSTED_AXIOMS
from np.research.exact_cover_columns.verify_laminar_rank import MODULES as SOURCE_MODULES


MODULES = (*SOURCE_MODULES, 'OrdinalBits', 'RankedCNF', 'LaminarCNFRoute',
           'FixedDecoderCNF', 'RankedCNFMinimum', 'DisjointCNF', 'RankedProductCNF',
           'LaminarProductCNF', 'RankedProductMinimum',
           'Count21CNFBounds', 'Count21CNFBinary', 'Count21CNFDensity',
           'Count21CNFFrontier', 'Count21CNFWitnesses',
           'CountRecoverySearch', 'RankedCNFPortfolio', 'LaminarCNFPortfolio')
FIXTURES = SOURCES / 'RankedCNFFixtures.lean'
PORTFOLIO_FIXTURES = SOURCES / 'RankedPortfolioFixtures.lean'
FRONTIER = ROOT / 'research/graph_deletion/FiniteRouteFrontier.lean'


def word_mask(word):
    return sum(1 << i for i, bit in enumerate(word) if bit)


def critical_inventory(target):
    def accepts(mask):
        return target.accepts(tuple(bool(mask & (1 << i)) for i in range(target.nvars)))

    critical = []
    for row in target.clauses:
        assert all(lit < 0 for lit in row) and len(set(row)) == len(row)
        variables = [-lit - 1 for lit in row]
        mask = sum(1 << variable for variable in variables)
        assert not accepts(mask)
        drops = []
        for i in variables:
            smaller = mask ^ (1 << i)
            assert accepts(smaller)
            drops.append([i, smaller, True])
        critical.append([mask, False, drops])
    for a, b in combinations((mask for mask, _, _ in critical), 2):
        assert a & ~b and b & ~a
    return critical


def clause_cost(rows):
    lengths = list(map(len, rows))
    return len(lengths), sum(lengths), max(lengths, default=0)


def interval_lengths(count):
    if not count:
        return [0]
    cutoff = count - 1
    return [1 + (cutoff >> (i + 1)).bit_count()
            for i in reversed(range(cutoff.bit_length())) if not cutoff & (1 << i)]


def replay_competitors():
    checked = dict(complete_normalized_cnfs=0, bounded_normalized_cnfs=0,
                   equivalent_normalized_cnfs=0, repeated_literal_cnfs=0)
    for n in range(4):
        full = (1 << (1 << n)) - 1
        clauses = [tuple(sign * (i + 1) for i, sign in enumerate(signs) if sign)
                   for signs in product((0, -1, 1), repeat=n)]
        masks = [sum(1 << w for w in range(1 << n)
                     if any(bool(w & (1 << (abs(lit) - 1))) == (lit > 0) for lit in clause))
                 for clause in clauses]
        maximum = len(clauses) if n < 3 else 3
        tally = 'complete_normalized_cnfs' if n < 3 else 'bounded_normalized_cnfs'
        for size in range(maximum + 1):
            for indices in combinations(range(len(clauses)), size):
                mask = full
                for i in indices:
                    mask &= masks[i]
                checked[tally] += 1
                count = mask.bit_count()
                optimum = ranked_cnf(count).target
                if mask != (1 << count) - 1 or optimum.nvars != n:
                    continue
                candidate = clause_cost([clauses[i] for i in indices])
                assert all(a <= b for a, b in zip(clause_cost(optimum.clauses), candidate))
                checked['equivalent_normalized_cnfs'] += 1
    for count in range(129):
        optimum = ranked_cnf(count).target
        n = optimum.nvars
        noisy = tuple(row + row for row in reversed(optimum.clauses))
        noisy += noisy[:1] + (((1, -1, 1),) if n else ())
        if noisy == optimum.clauses:
            continue
        candidate = CNF(n, noisy)
        for mask in range(1 << n):
            word = tuple(bool(mask & (1 << i)) for i in range(n))
            assert candidate.accepts(word) == (mask < count)
        assert all(a <= b for a, b in zip(clause_cost(optimum.clauses), clause_cost(candidate.clauses)))
        checked['repeated_literal_cnfs'] += 1
    return checked


def replay(output):
    lines = iter(output.splitlines())
    intervals = [(count, None) for count in range(129)]
    high, full = 1 << 149, 1 << 150
    intervals.extend(((high + 3, (0, 1, high + 2, high + 3, full - 1)),
                      (full, (0, 1, high + 2, full - 1))))
    checked = dict(complete_intervals=129, wide_intervals=2, complete_worlds=0, sampled_worlds=0,
                   exact_round_trips=0, tagged_layouts=0, tagged_round_trips=0,
                   critical_supports=0, critical_drops=0)
    for count, samples in intervals:
        actual = json.loads(next(lines))
        encoding = ranked_cnf(count)
        target = encoding.target
        n = target.nvars
        assert actual['variables'] == n == (max(0, count - 1)).bit_length()
        assert actual['clauses'] == [list(clause) for clause in target.clauses]
        lengths = interval_lengths(count)
        assert [len(row) for row in actual['clauses']] == lengths
        assert target.parameters == dict(n=n, m=len(lengths), L=sum(lengths), k=max(lengths, default=0),
                                         k_bound=None, variable_id_bits=max(1, n.bit_length()), witness_bits=n)
        critical = critical_inventory(target)
        assert actual['critical'] == critical
        checked['critical_supports'] += len(critical)
        checked['critical_drops'] += sum(len(drops) for _, _, drops in critical)
        expected = []
        ordinals = range(1 << n) if samples is None else samples
        checked['complete_worlds' if samples is None else 'sampled_worlds'] += len(ordinals)
        for ordinal in ordinals:
            word = tuple(bool(ordinal & (1 << i)) for i in range(n))
            assert target.accepts(word) == (ordinal < count)
            if ordinal < count:
                rank, tag = encoding.decode(word)
                assert (rank, tag) == (ordinal, 0)
                expected.append([ordinal, rank, word_mask(encoding.encode(rank, tag))])
                checked['exact_round_trips'] += 1
            else:
                expected.append([ordinal])
        assert actual['worlds'] == expected

    for count in range(25):
        for factor in (2, 3, 5):
            encoding = replace(ranked_cnf(count * factor), source_count=count, divisor=factor)
            if (count, factor) == (21, 3):
                assert encoding == one_constraint_multiple(count, 6)
            expected = []
            for rank in range(count):
                for tag in range(factor):
                    word = encoding.encode(rank, tag)
                    source, fiber = encoding.decode(word)
                    mask = word_mask(word)
                    assert (source, fiber, mask) == (rank, tag, rank * factor + tag)
                    expected.append([rank, tag, mask, source, fiber])
            assert json.loads(next(lines)) == expected
            checked['tagged_layouts'] += 1
            checked['tagged_round_trips'] += len(expected)
    checked.update(replay_covers(lines))
    checked.update(replay_products(lines))
    checked.update(replay_competitors())
    assert next(lines, None) is None
    return checked


def replay_covers(lines):
    examples = ((0, (), 0),
                (1, (), 0),
                (2, ((0,), (0, 1), (1,)), 0),
                (3, ((0, 2), (1, 2)), 0),
                (2, ((0, 1), (1,), (), (0, 1)), 0),
                (2, ((0,),) * 3 + ((1,),) * 7, 3),
                ((1 << 512) + 1, ((0,), (1,), ()), 0))
    checked = dict(cover_profiles=len(examples), cover_exact_round_trips=0, cover_tagged_round_trips=0,
                   cover_product_round_trips=0)
    for elements, rows, factor in examples:
        actual = json.loads(next(lines))
        instance = ExactCover(elements, rows)
        plan = analyze(instance)
        if plan is None:
            assert actual == dict(decision=None, exact=None, product=None, witnesses=[],
                                  product_witnesses=[], tagged=[])
            continue
        decision = decision_target(plan)
        encoding = ranked_cnf(plan.count)
        product_encoding = ranked_cnf(plan.count, radices=plan.radices)
        assert actual['decision'] == [decision.nvars, len(decision.clauses)]
        assert actual['exact'] == [encoding.target.nvars, len(encoding.target.clauses)]
        assert actual['product'] == [product_encoding.target.nvars, len(product_encoding.target.clauses)]
        exact, tagged, split = [], [], []
        tagged_code = one_constraint_multiple(plan.count, 6) if factor else None
        if factor:
            assert tagged_code.divisor == factor
        for rank in range(plan.count):
            source = plan.unrank(rank)
            assert instance.accepts(source)
            model = encoding.encode(rank)
            recovered, _ = encoding.decode(model)
            exact.append([rank, word_mask(source), word_mask(model), word_mask(plan.unrank(recovered))])
            model = product_encoding.encode(rank)
            recovered, _ = product_encoding.decode(model)
            split.append([rank, word_mask(source), word_mask(model), word_mask(plan.unrank(recovered))])
            for tag in range(factor):
                model = tagged_code.encode(rank, tag)
                recovered, recovered_tag = tagged_code.decode(model)
                tagged.append([rank, tag, word_mask(model), word_mask(plan.unrank(recovered)), recovered_tag])
        assert actual['witnesses'] == exact and actual['tagged'] == tagged
        assert actual['product_witnesses'] == split
        checked['cover_exact_round_trips'] += len(exact)
        checked['cover_tagged_round_trips'] += len(tagged)
        checked['cover_product_round_trips'] += len(split)
    return checked


def product_cases():
    yield (), None
    for i in range(1, 5):
        yield (i,), None
        for j in range(1, 5):
            yield (i, j), None
            for k in range(1, 5):
                yield (i, j, k), None
    yield (3, 7), None
    yield (7, 3), None
    yield (1, 3, 1, 7, 1), None
    yield ((1 << 70) + 3, 3, 1 << 80), (0, 1, (1 << 70) + 2, (1 << 70) + 3,
                                        3 << 71, 1 << 152, (1 << 153) - 1)


def product_ordinal(mask, radices, widths):
    place, ordinal = 1, 0
    for radix, bits in zip(radices, widths, strict=True):
        digit = mask & ((1 << bits) - 1)
        if digit >= radix:
            return None
        ordinal += digit * place
        place *= radix
        mask >>= bits
    return ordinal


def replay_products(lines):
    checked = dict(complete_products=0, wide_products=0, complete_product_worlds=0,
                   sampled_product_worlds=0, product_round_trips=0,
                   product_critical_supports=0, product_critical_drops=0)
    for radices, samples in product_cases():
        actual = json.loads(next(lines))
        count = prod(radices)
        encoding = ranked_cnf(count, radices=radices)
        target = encoding.target
        widths = [(d - 1).bit_length() for d in radices]
        n = target.nvars
        lengths = [width for d in radices for width in interval_lengths(d)]
        assert actual['variables'] == n == sum(widths)
        assert actual['clauses'] == [list(row) for row in target.clauses]
        assert [len(row) for row in actual['clauses']] == lengths
        assert target.parameters == dict(n=n, m=len(lengths), L=sum(lengths), k=max(lengths, default=0),
                                         k_bound=None, variable_id_bits=max(1, n.bit_length()), witness_bits=n)
        critical = critical_inventory(target)
        assert actual['critical'] == critical
        checked['product_critical_supports'] += len(critical)
        checked['product_critical_drops'] += sum(len(drops) for _, _, drops in critical)
        masks = range(1 << n) if samples is None else samples
        checked['complete_products' if samples is None else 'wide_products'] += 1
        checked['complete_product_worlds' if samples is None else 'sampled_product_worlds'] += len(masks)
        expected = []
        for mask in masks:
            word = tuple(bool(mask & (1 << i)) for i in range(n))
            ordinal = product_ordinal(mask, radices, widths)
            assert target.accepts(word) == (ordinal is not None)
            if ordinal is None:
                expected.append([mask])
            else:
                assert encoding.decode(word) == (ordinal, 0)
                expected.append([mask, ordinal, word_mask(encoding.encode(ordinal))])
                checked['product_round_trips'] += 1
        if samples is None:
            assert {row[1] for row in expected if len(row) == 3} == set(range(count))
        assert actual['worlds'] == expected
    return checked


def main():
    limit_memory(1140)
    formal = ROOT / 'formal'
    pin = (formal / 'lean-toolchain').read_text(encoding='utf-8').strip()
    cached = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', cached if cached.is_dir() else Path.home() / '.elan'))
    toolchain = pin.replace('/', '--').replace(':', '---')
    executable = elan / 'toolchains' / toolchain / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    paths = [FRONTIER, *(SOURCES / f'{name}.lean' for name in MODULES)]
    tracked = [*paths, FIXTURES, PORTFOLIO_FIXTURES, Path(__file__), formal / 'lean-toolchain',
               SOURCES.parent / 'laminar_rank.py', SOURCES.parent / 'replay_ranked_portfolio.py',
               ROOT / 'encodings/rank_encodings.py', ROOT / 'encodings/cover_incidence.py', ROOT / 'model.py']

    def hashes():
        return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in tracked}

    inputs = hashes()
    scratch_root = ROOT / 'tmp'
    scratch_root.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='ranked-cnf-', dir=scratch_root) as directory:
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
        audit = scratch / 'RankedCNFAudit.lean'
        audit.write_text(''.join(f'import {path.stem}\n' for path in paths) +
                         ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        checks = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                            lean(audit.name))
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in checks}
        assert len(declarations) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(used) <= TRUSTED_AXIOMS for used in axioms.values())
        (scratch / FIXTURES.name).write_bytes(FIXTURES.read_bytes())
        replayed = replay(lean('--run', FIXTURES.name))
        (scratch / PORTFOLIO_FIXTURES.name).write_bytes(PORTFOLIO_FIXTURES.read_bytes())
        replayed.update(replay_portfolio(lean('--run', PORTFOLIO_FIXTURES.name)))

    assert hashes() == inputs
    receipt = {'successful': True, 'toolchain': pin, 'target_replay': replayed, 'audited_declarations': axioms,
               'sha256': inputs, 'peak_job_commit_bytes': peak_memory()}
    output = ROOT / 'results/exact-cover-ranked-cnf-lean.json'
    output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Target replay {replayed}.')


if __name__ == '__main__':
    main()
