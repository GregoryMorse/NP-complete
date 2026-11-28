"""Bounded-memory Lean replay and independent integer/count/certificate checks."""
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parents[2]
sys.path.insert(0, str(WORKSPACE))
from np.optimality.memory import limit_memory, peak_memory

GOOD = (0, 7, 11, 12, 17, 18, 29, 30, 35, 36, 40, 47, 53, 54, 57, 58)


def holds(row, world):
    return any(bool(world & (1 << (abs(lit)-1))) == (lit > 0) for lit in row)


def check_certificate(data):
    def require(condition):
        if not condition:
            raise ValueError('invalid word-addition certificate')
    metadata = dict(schema_version=1, contract='decision', boundary=6, private=1,
                    maximum_clause_width=3, clause_count_bound=None,
                    whole_reduction_optimality=False)
    require(set(data) == set(metadata) | {'order', 'catalogue', 'nodes'})
    for key, expected in metadata.items():
        require(type(data[key]) is type(expected) and data[key] == expected)
    order, rows, nodes = data['order'], data['catalogue'], data['nodes']
    require(type(order) is list and type(rows) is list)
    require(all(type(u) is int for u in order) and sorted(order) == list(GOOD))
    expected_rows = [list(sign*v for sign, v in zip(signs, variables))
                     for size in range(4)
                     for variables in itertools.combinations(range(1, 8), size)
                     for signs in itertools.product((-1, 1), repeat=size)]
    require(rows == expected_rows and all(type(lit) is int for row in rows for lit in row))
    require(type(nodes) is list and 0 < len(nodes) <= 10000)
    seen = set()

    def visit(index, depth, pool):
        require(type(index) is int and 0 <= index < len(nodes) and index not in seen)
        seen.add(index)
        node = nodes[index]
        base = {'index', 'depth', 'pool'}
        require(type(node) is dict and set(node) in (base | {'negative_world'}, base | {'children'}))
        require(type(node['index']) is int and node['index'] == index)
        require(type(node['depth']) is int and node['depth'] == depth)
        require(node['pool'] == pool and all(type(c) is int for c in node['pool']))
        if 'negative_world' in node:
            u = node['negative_world']
            require(type(u) is int and 0 <= u < 128 and u % 64 not in GOOD)
            require(all(holds(rows[c], u) for c in pool))
        else:
            require(depth < len(order) and type(node['children']) is list and len(node['children']) == 2)
            for u, child in zip((order[depth], order[depth]+64), node['children']):
                visit(child, depth+1, [c for c in pool if holds(rows[c], u)])
    visit(0, 0, list(range(len(rows))))
    require(seen == set(range(len(nodes))))
    return dict(nodes=len(seen), negative_leaves=sum('negative_world' in n for n in nodes),
                complete_catalogue_rows=len(rows), clause_count_bound=None)


def corruptions(data):
    branch = next(i for i, n in enumerate(data['nodes']) if 'children' in n)
    leaf = next(i for i, n in enumerate(data['nodes']) if 'negative_world' in n)
    edits = [lambda d: d.update(private=True),
             lambda d: d.update(clause_count_bound=100),
             lambda d: d['order'].__setitem__(0, d['order'][1]),
             lambda d: d['catalogue'][1].__setitem__(0, True),
             lambda d: d['nodes'][branch]['children'].pop(),
             lambda d: d['nodes'][leaf].update(negative_world=0),
             lambda d: d['nodes'][leaf]['pool'].pop(),
             lambda d: d['nodes'].append(d['nodes'][-1])]
    for edit in edits:
        changed = json.loads(json.dumps(data))
        edit(changed)
        try:
            check_certificate(changed)
        except (ValueError, TypeError, IndexError, KeyError):
            continue
        raise AssertionError('corrupted certificate accepted')
    return len(edits)


def native_checks(data):
    from np.circuits import CircuitCNF
    circuit = CircuitCNF(4, constant=False)
    outputs = circuit.add_words_modular((1, 3), (2, 4))
    assert outputs == (5, 8) and circuit.next_variable == 9
    reindex = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 8: 6, 6: 7, 7: 8}
    rows = [[(1 if lit > 0 else -1)*reindex[abs(lit)] for lit in row]
            for row in circuit.clauses]
    assert set(data) == {'rows', 'exact_sources', 'strict_sources', 'exact_targets', 'strict_targets'}
    assert rows == data['rows']
    def integers(value):
        if type(value) is list:
            return all(integers(x) for x in value)
        return type(value) is int
    assert all(integers(value) for value in data.values())
    assert len(rows) == 14 and sum(map(len, rows)) == 40 and max(map(len, rows)) == 3
    exact, strict = [0]*64, [0]*64
    for u in range(256):
        if all(holds(row, u) for row in rows):
            exact[u % 64] += 1
    for u in range(512):
        if all(holds(row, u) for row in rows):
            strict[u % 64] += 1
    for u in range(64):
        a, b, s = u & 1, (u >> 1) & 1, (u >> 4) & 1
        a += 2*((u >> 2) & 1)
        b += 2*((u >> 3) & 1)
        s += 2*((u >> 5) & 1)
        assert (u in GOOD) == ((a+b) % 4 == s)
        assert exact[u] == int((a+b) % 4 == s)
        assert strict[u] == 2*exact[u]
    assert sum(exact) == 16 and sum(strict) == 32
    completions = {}
    for source in range(16):
        a0, b0, a1, b1 = (bool(source & (1 << i)) for i in range(4))
        expected = source | (int(a0 != b0) << 4) | (int((a1 != b1) != (a0 and b0)) << 5)
        expected |= int(a0 and b0) << 6
        expected |= int(a1 != b1) << 7
        completions[source] = expected
    assert data['exact_sources'] == [[u, completions[u], u] for u in range(16)]
    assert data['strict_sources'] == [[u, tag, completions[u] | (tag << 8), u, tag]
                                      for u in range(16) for tag in (0, 1)]
    assert sorted(data['exact_targets']) == sorted([[v, u, v] for u, v in completions.items()])
    assert sorted(data['strict_targets']) == sorted([[v | (tag << 8), u, tag, v | (tag << 8)]
        for u, v in completions.items() for tag in (0, 1)])
    return dict(exact_target_worlds=256, strict_target_worlds=512,
                boundary_fibers=64, exact_models=16, strict_models=32,
                source_inverse_pairs=48, target_inverse_pairs=48,
                n=8, m=14, occurrences=40, maximum_width=3,
                strict_reference_is_not_a_useful_smaller_variant=True)


def native_corruptions(fixture):
    edits = [lambda d: d['rows'][0].__setitem__(0, -d['rows'][0][0]),
             lambda d: d['rows'].pop(), lambda d: d['exact_sources'].pop(),
             lambda d: d['exact_sources'][0].__setitem__(1, 1),
             lambda d: d['strict_sources'][0].__setitem__(1, False),
             lambda d: d['strict_sources'].pop(),
             lambda d: d['exact_targets'][0].__setitem__(2, 1),
             lambda d: d['strict_targets'][0].__setitem__(3, 1)]
    for edit in edits:
        changed = json.loads(json.dumps(fixture)); edit(changed)
        try:
            native_checks(changed)
        except (AssertionError, ValueError, TypeError, IndexError):
            continue
        raise AssertionError('corrupted native/inverse fixture accepted')
    return len(edits)


def check_fixtures(text):
    fixture = json.loads(text)
    data = json.loads((ROOT/'certificate.json').read_text(encoding='utf-8'))
    from np.research.word_addition.build_certificate import emit, PROOF
    assert PROOF.read_text(encoding='utf-8') == emit(data)
    return dict(certificate=check_certificate(data), native=native_checks(fixture),
                rejected_corruptions=corruptions(data),
                native_rejected_corruptions=native_corruptions(fixture))


def main():
    start = time.monotonic(); memory = limit_memory(1800)
    sys.stdout.reconfigure(encoding='utf-8')
    formal = WORKSPACE/'np/formal'; parent = formal/'verification.json'
    prior = json.loads(parent.read_text(encoding='utf-8'))
    assert prior['successful'], 'Run python np/formal/verify.py first'
    for relative, expected in prior['sha256'].items():
        assert hashlib.sha256((WORKSPACE/'np'/relative).read_bytes()).hexdigest() == expected, relative
    modules = ['ProjectedCatalogue', 'TwoBitAddition/Exclusion', 'TwoBitAddition/Bounds']
    names = []; paths = []
    for module in modules:
        path = formal/'NPFormal'/f'{module}.lean'; paths.append(path)
        source = path.read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native', source, re.M)
        namespace = 'ProjectedCatalogue' if module == 'ProjectedCatalogue' else 'TwoBitAddition'
        names += ['NPFormal.'+namespace+'.'+name for name in
                  re.findall(r'^(?:def|theorem|abbrev|instance) (\w+)', source, re.M)]
    found = {name: prior['audited_declarations'][name] for name in names}
    assert len(names) == len(set(names))
    assert all(set(used) <= {'propext','Classical.choice','Quot.sound'} for used in found.values())
    pin = (formal/'lean-toolchain').read_text(encoding='utf-8').strip()
    lean = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan'))/'toolchains'/pin.replace('/', '--').replace(':', '---')/'bin/lean.exe'
    result = subprocess.run([str(lean), '--run', str(ROOT/'Fixtures.lean')], cwd=formal,
                            env=dict(os.environ, LEAN_PATH=str(formal/'.lake/build/lib/lean')),
                            capture_output=True, text=True, encoding='utf-8', timeout=180)
    if result.returncode: raise RuntimeError(result.stdout+result.stderr)
    checked = check_fixtures(result.stdout)
    assert json.loads(result.stdout) == json.loads((ROOT/'examples.json').read_text(encoding='utf-8'))
    paths += [ROOT/name for name in ('Fixtures.lean','build_certificate.py','certificate.json','examples.json','verify.py','README.md')]
    report = dict(successful=True, canonical_admission=True,
                  scope='Retained six-port two-bit modular addition; width-three private-variable minimum only. No clause/literal or whole-reduction optimum.',
                  source_base='workspace',
                  source_sha256={p.relative_to(WORKSPACE).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
                  canonical_parent_sha256=hashlib.sha256(parent.read_bytes()).hexdigest(),
                  audited_declarations=found, proof_source='current canonical kernel audit',
                  **checked, memory=memory, peak_job_commit_bytes=peak_memory(),
                  elapsed_seconds=time.monotonic()-start)
    (ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('audited_declarations','source_sha256')}))


if __name__ == '__main__':
    main()
