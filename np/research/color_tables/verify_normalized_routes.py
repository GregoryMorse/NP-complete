"""Audit typed normalized-color routes and compare every small source word and tag."""

from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from np.lab import models, oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, has_tagged_witnesses, recover_count
from np.registry import registry
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.research.verify_ranked_counted_routes import orbit
from np.routing import build_route, route_registry

from . import normalized_routes as recipes
from .verify_raw_coloring import graph_packet


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = 'results/normalized-color-routes-lean.json'
INPUTS = (
    'research/color_tables/normalized_routes.py', 'research/color_tables/verify_normalized_routes.py',
    'research/color_tables/raw_coloring_routes.py', 'research/color_tables/verify_raw_coloring.py',
    'research/clique_partitions/partition_cnf_routes.py', 'formal/generate_numeric_routes.py',
    'research/verify_ranked_counted_routes.py', 'research/ranked_counted_routes.py',
    'registry.py', 'routing.py', 'routes.json', 'reductions.json', 'reductions.py', 'lab.py',
)
DEPENDENCIES = ('results/normalized-color-cnf-lean.json', 'results/raw-coloring-cnf-lean.json',
                'results/ranked-counted-routes-lean.json')


def check(row, p, observed, report):
    built = build_route(row['id'], p)
    exact = row['counting'] == 'bijective'
    k = 1 if exact else row['count_factor']
    assert count_factor(built) == k
    originals = set(oracle_models(p))
    assert observed['id'] == row['id'] and observed['source'] == graph_packet(p)
    assert observed['factors'] == recipes.factors(row)
    expected = [[list(w), tag, list(w), tag] for w in sorted(originals) for tag in range(k)]
    assert sorted(observed['inverse']) == expected
    images = set()
    for w in originals:
        encoded = built.encode(w)
        lifts = {encoded} if exact else orbit(encoded, k)
        assert len(lifts) == k and images.isdisjoint(lifts)
        assert all(built.target.accepts(out) and built.decode(out) == w for out in lifts)
        if exact:
            assert built.encode(built.decode(encoded)) == encoded
        elif has_tagged_witnesses(built):
            for tag in range(k):
                out = encode_with_tag(built, w, tag)
                assert out in lifts and decode_with_tag(built, out) == (w, tag)
        images.update(lifts)
    assert len(images) == k * len(originals) and recover_count(built, len(images)) == len(originals)
    if originals and not exact:
        assert len(images) > len(originals)
    q = built.target.parameters
    if q.get('witness_bits', 13) <= 12 or ('witness_bits' not in q and q.get('n_v', 7) <= 6):
        assert set(models(built.target)) == images
        report['complete'] += 1
    report['profiles'] += 1
    report['originals'] += len(originals)
    report['lifts'] += len(images)
    report['positive' if originals else 'negative'] += 1
    if len(originals) > 1:
        report['multiple'] += 1


def replay_groups(run, prelude, rows, calls):
    """Keep the checked build alive while running the large graph fixtures.

    A single deletion fan can exceed the standard 180-second batch timeout.
    Reuse the exact audited directory, executable and import path, with a
    separate time limit for each large route and the same job memory limit.
    """
    context, = run('import Lean.Data.Json', [
        '  IO.println (Lean.toJson [(← IO.currentDir).toString, (← IO.appPath).toString, '
        '((← IO.getEnv "LEAN_PATH").getD "")]).compress'
    ], 1)
    work, executable, imports = context
    fixture = Path(work) / 'LargeReplay.lean'
    assert (fixture.parent / (recipes.NAMESPACE + '.olean')).is_file()
    large = {'feedback-vertex-set', 'directed-feedback-arc-set', 'directed-feedback-vertex-set',
             'odd-cycle-transversal', 'max-cut'}
    start = 0
    while start < len(rows):
        if rows[start]['target'] in large:
            end = start + 1
            print('Replaying ' + rows[start]['id'], flush=True)
            fixture.write_text(prelude + '\ndef main : IO Unit := do\n' + calls[start] + '\n', encoding='utf-8')
            proc = subprocess.run([executable, '-j', '1', '-s', '8192', '--run', fixture.name],
                                  cwd=work, env=dict(os.environ, LEAN_PATH=imports),
                                  encoding='utf-8', capture_output=True, timeout=1200)
            if proc.returncode:
                raise RuntimeError(proc.stdout + proc.stderr)
            records = [json.loads(line) for line in proc.stdout.splitlines()]
        else:
            end = start + 1
            while end < min(start+4, len(rows)) and rows[end]['target'] not in large:
                end += 1
            records = run(prelude, calls[start:end], 4)
        yield rows[start:end], records
        start = end


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    rows = recipes.selected(data, catalogue)
    program, (prelude, calls), names, ids = recipes.generate(data, catalogue)
    declarations = [*recipes.PROBES, *recipes.theorems(names)]
    reports = {r['id']: Counter() for r in rows}
    local = (*LOCAL, 'hamiltonian_ports', 'clique_partitions', 'exact_cover_columns/formal')
    with checked_build(
        ROOT, modules=recipes.IMPORTS, inputs=INPUTS, receipts=DEPENDENCIES,
        local_roots=tuple(ROOT/'research'/name for name in local),
        namespace=recipes.NAMESPACE, generated=program, declarations=declarations,
    ) as (run, metadata):
        for group, records in replay_groups(run, prelude, rows, calls):
            cases = ((r, p) for r in group
                     for p in recipes.fixtures(r['source'], recipes.raw.large_layout(r)))
            for observed, (row, p) in zip(records, cases, strict=True):
                check(row, p, observed, reports[row['id']])
    assert all(stats['positive'] and stats['negative'] for stats in reports.values())
    result = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in rows},
                  factors={r['id']: recipes.factors(r) for r in rows}, profiles=reports,
                  program_sha256=sha256(program.encode()).hexdigest(),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(sum(reports.values(), Counter()), flush=True)


if __name__ == '__main__':
    main()
