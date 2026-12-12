"""Use checked library imports when replaying local Lean route families."""

from hashlib import sha256
import json


def audited_library(root, closure, inputs):
    """Return the cache and audit digest for a matching dependency closure."""
    formal = root / 'formal'
    cache = formal / '.lake/build/lib/lean'
    baseline = formal / 'verification.json'
    if not baseline.is_file() or not cache.is_dir():
        return None
    report_bytes = baseline.read_bytes()
    report = json.loads(report_bytes)
    if report['successful'] and all(
        inputs[p.relative_to(root).as_posix()] == report['sha256'].get(p.relative_to(root).as_posix())
        and (cache / p.relative_to(base).with_suffix('.olean')).is_file()
        for base, p in closure if p.is_relative_to(formal)
    ):
        return cache, sha256(report_bytes).hexdigest()
    return None


def build_local(lean, root, work, closure):
    """Rebuild the focused modules while reusing the matching library."""
    local = [(base, p) for base, p in closure if not p.is_relative_to(root / 'formal')]
    print(f'Building {len(local)} local modules against the audited library', flush=True)
    for base, path in local:
        relative = path.relative_to(base)
        output = work / relative.with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        lean(base, '-o', str(output), str(relative))
