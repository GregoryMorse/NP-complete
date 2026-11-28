"""Refresh catalogue/formal evidence only after the existing integrity checks pass."""
import csv
import hashlib
import io
import json
import subprocess
import sys
import time
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.optimality.memory import limit_memory, peak_memory
from np.tests.test_formal_artifacts import FormalArtifactTests


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    started = time.perf_counter()
    memory = limit_memory(2000)
    generated = ['inventory.csv', 'catalog.csv', 'inventory_summary.json', 'NP_INVENTORY.md',
                 'PROBLEMS.md', 'family_inventory.json', 'FAMILIES.md']
    before = {name: digest(ROOT/name) for name in generated}
    for script in ('build_inventory.py', 'build_family_inventory.py'):
        run = subprocess.run([sys.executable, str(ROOT/'tools'/script)], cwd=ROOT.parent,
                             text=True, encoding='utf-8', capture_output=True, timeout=120)
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
    if before != {name: digest(ROOT/name) for name in generated}:
        raise AssertionError('catalogue regeneration changed the saved source snapshot')

    stream = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromNames([
        'np.tests.test_catalogs', 'np.tests.test_family_layout', 'np.tests.test_formal_artifacts'])
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    print(stream.getvalue())
    if not result.wasSuccessful():
        return 1

    # Exercise the evidence-equality assertion without changing the real atlas.
    atlas_path = ROOT/'optimality_atlas.json'
    stale_atlas = json.loads(atlas_path.read_text(encoding='utf-8'))
    stale_atlas['shared_formal_components']['components'].pop()
    read_text = Path.read_text

    def stale_read(path, *args, **kwargs):
        return json.dumps(stale_atlas) if path == atlas_path else read_text(path, *args, **kwargs)

    case = FormalArtifactTests('test_helper_exclusions_reuse_current_complete_catalogues_without_global_upgrade')
    with patch.object(Path, 'read_text', stale_read):
        try:
            case.test_helper_exclusions_reuse_current_complete_catalogues_without_global_upgrade()
        except AssertionError:
            pass
        else:
            raise AssertionError('formal integrity check accepted a stale atlas component set')

    previous = json.loads((ROOT/'results/verification.json').read_text(encoding='utf-8'))
    ranked_unchanged = previous['sha256'].get('np/ranked_catalog.csv') == digest(ROOT/'ranked_catalog.csv')
    if not ranked_unchanged:
        raise AssertionError('ranked queue changed relative to the saved full run')
    names = generated + ['BOUNDED_ACCEPTANCE.md', 'CENSUS.md', 'PARAMETERS.md', 'PARSIMONY.md',
        'README.md', 'curated_inventory.json', 'formal/verification.json', 'optimality/proof_reuse.py',
        'optimality_atlas.json', 'parsimony_audit.json', 'parsimony_inventory.csv', 'ranked_catalog.csv',
        'tests/test_catalogs.py', 'tests/test_family_layout.py', 'tests/test_formal_artifacts.py',
        'tools/build_family_inventory.py', 'tools/build_inventory.py', 'tools/build_parameters.py',
        'tools/build_parsimony_audit.py', 'tools/build_status.py', 'tools/catalog_views.py',
        'tools/verify_integrity.py']
    with (ROOT/'inventory.csv').open(encoding='utf-8', newline='') as source:
        records = sum(1 for _ in csv.DictReader(source))
    report = dict(successful=True,
        scope='catalog, family layout, parsimony inventory and existing formal evidence integrity; no solver or new reduction implementation claimed',
        snapshot='2026-11-05', source_records=records, tests_run=result.testsRun,
        failures=len(result.failures), errors=len(result.errors),
        sha256={name: digest(ROOT/name) for name in sorted(set(names))}, test_log=stream.getvalue(),
        regeneration_idempotent=True, ranked_queue_matches_prior_full_verification=ranked_unchanged,
        elapsed_seconds=time.perf_counter()-started, memory=memory,
        peak_job_commit_bytes=peak_memory(), stale_atlas_regression_rejected=True)
    (ROOT/'results/inventory_verification.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in report.items() if k not in ('sha256', 'test_log')}, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
