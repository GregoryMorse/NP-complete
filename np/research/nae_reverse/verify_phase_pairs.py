"""Replay the exact positive NAE phase-alias variant."""

import json
from pathlib import Path

from np.families.boolean import TripleFormula
from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.triples.verify import packet, samples
from np.transforms.boolean import nae_positive

from .phase_pairs import compact_positive_nae, eliminated_pair_rows
from .verify import code, words, world_size
from .verify_positive import small_sources


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IMPORTS = 'import PositiveNaePhasePairs\nimport TripleProbes\n'
GENERATED = IMPORTS + """
namespace NPFormal.PhasePairsAudit
open TripleBridge PositiveNaeWitnesses CSPRouteProbes

def input (b : Bool) : View (sourceProblem (signedKind b)) :=
  let base := TripleProbes.view (signedKind b) true
  { base with samples := base.samples ++
      [⟨⟨2,[⟨⟨0,false⟩,⟨1,true⟩,⟨1,true⟩⟩]⟩,by cases b <;> rfl⟩] }

end NPFormal.PhasePairsAudit
"""
THEOREMS = tuple('NPFormal.PositiveNaePhasePairs.' + name for name in (
    'original_good', 'body_good', 'same_tape', 'tape_inclusion',
    'exact_savings', 'exactCompact', 'output_savings',
))


def callable_case(flag, target):
    return (
        f'  NPFormal.CSPRouteProbes.probes "compact-{flag}" '
        f'(.cons (NPFormal.PositiveNaePhasePairs.exactCompact {flag}).toUniform (.identity _)) (fun _ => rfl) '
        f'(NPFormal.PhasePairsAudit.input {flag}) (NPFormal.TripleProbes.view .{target} false)'
    )


def expected(source, flag):
    built = compact_positive_nae(source)
    target = built.target
    forwards = [[code(source, w), code(target, built.encode(w)), code(source, w)] for w in words(source)]
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = [[code(target, w), code(source, built.decode(w)), code(target, w)]
               for w in words(target)] if complete else []
    return dict(route=f'compact-{flag}', source=packet(source), target=packet(target), factors=[1],
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forwards), reverse=sorted(reverse))


def exhaustive():
    stats = dict(profiles=0, strictly_smaller=0, rows_saved=0, forward_pairs=0)
    for kind in ('nae-3sat','normalized-nae-3sat'):
        for source in small_sources(kind):
            before, after = nae_positive(source), compact_positive_nae(source)
            gap = eliminated_pair_rows(source)
            assert before.target.nvars == after.target.nvars
            assert len(before.target.clauses) == len(after.target.clauses) + gap
            assert set(after.target.clauses) <= set(before.target.clauses)
            source_words = set(words(source))
            pairs = {after.encode(w) for w in source_words}
            assert set(words(after.target)) == pairs and len(pairs) == len(source_words)
            assert all(after.decode(after.encode(w)) == w for w in source_words)
            assert all(after.encode(after.decode(w)) == w for w in pairs)
            stats['profiles'] += 1
            stats['strictly_smaller'] += gap > 0
            stats['rows_saved'] += gap
            stats['forward_pairs'] += len(pairs)
    assert stats['strictly_smaller'] > 0
    return stats


def main():
    memory = limit_memory(1450)
    modes = (('false','positiveNae','nae-3sat'),('true','normalizedPositiveNae','normalized-nae-3sat'))
    with checked_build(
        ROOT, modules=('PositiveNaePhasePairs','TripleProbes'),
        local_roots=(HERE, ROOT/'research'/'triples', ROOT/'research'/'exact_one_reverse'),
        inputs=('research/nae_reverse/verify_phase_pairs.py', 'research/nae_reverse/phase_pairs.py'),
        receipts=('results/nae-positive-routes-lean.json',),
        namespace='PhasePairsAudit', generated=GENERATED, declarations=THEOREMS,
    ) as (replay, metadata):
        refs = [expected(source,flag) for flag,_,kind in modes for source in
                [*samples(kind,True),TripleFormula(2,((-1,2,2),),kind)]]
        found = replay('import PhasePairsAudit\n', [callable_case(flag,target) for flag,target,_ in modes], 2)
        for observed, reference in zip(found, refs, strict=True):
            strict_equal(normalize(observed), reference)
        stats = exhaustive()
    report = dict(successful=True, replay=stats, cross_language_profiles=len(refs),
                  memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/nae-positive-phase-pairs-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(stats, flush=True)


if __name__ == '__main__':
    main()
