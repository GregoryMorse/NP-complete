"""Check both SM10 constructors, literal order, sizes and exact witness maps."""

import json
from pathlib import Path

from np.families.set_matching import matching_oracle, oracle_work
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.graph_deletion.verify_registered_routes import summarize
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from .registered_sm10 import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, direct_fixtures, generate, selected
from .verify_registered_routes import fixtures, inventory, words


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = tuple('NPFormal.ExactOneMatching.' + name for name in (
    'emit_injective','dimensions','candidate_inj','candidate_complete','output_position','output_valid_iff',
    'source_semantics','encode_covered','covered_closed','pick_agrees','decode_satisfies',
    'decode_encode_rows','encode_decode_rows','reduction',
))


def independent(p, built):
    if oracle_work(built.target, 40_000) > 40_000:
        return False
    source = words(p)
    target = set(matching_oracle(built.target))
    assert {built.encode(w) for w in source} == target
    assert all(built.encode(built.decode(w)) == w for w in target)
    assert len(source) == len(target)
    return True


def main():
    memory = limit_memory(1450)
    definitions,catalogue = registry(),route_registry()
    module,(prelude,ordinary,direct),names,ids = generate(definitions,catalogue)
    routes = selected(definitions,catalogue)
    declarations = [*PROOFS,*(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in names
                             for suffix in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}
    counts = dict(profiles=0,positive=0,total_matchings=0)

    def direct_profiles():
        for key,(domain,*_) in STEPS.items():
            entry = entries[key]
            for p in direct_fixtures(domain):
                built = build_reduction(key,p)
                fields = evaluate_formula(formula_spec(entry),entry,p)
                assert fields == predict_parameters(entry,p) == built.target.parameters
                if independent(p,built):
                    total = len(words(p))
                    counts['profiles'] += 1
                    counts['positive'] += total > 0
                    counts['total_matchings'] += total
                yield inventory(key,built,[key])

    def route_profiles():
        for r in routes:
            for p in fixtures(r['source']):
                yield inventory(r['id'],build_route(r['id'],p),r['steps'])

    local = ('graph_deletion','triples','color_tables','maxsat','steiner','cuts','quadratic','pseudo_boolean',
             'set_cover_ilp','dominating_set','exact_one_reverse','nae_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS,*PROBE_IMPORTS), local_roots=(HERE,*(ROOT/'research'/p for p in local)),
        inputs=('research/set_matching/registered_sm10.py','research/set_matching/verify_registered_sm10.py',
                'encodings/set_matching_sizes.py','families/boolean.py'),
        receipts=('results/matching-registered-routes-lean.json','results/matching-occurrence-cycle-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=declarations,
    ) as (replay, metadata):
        def replay_groups(calls):
            for first in range(0,len(calls),6):
                group = ['  let finite := finiteSamples.toOption.getD []',
                         '  let binary := binarySamples.toOption.getD []', *calls[first:first+6]]
                yield from replay(prelude,group,len(group))

        stats = dict(direct=summarize(replay_groups(direct),direct_profiles()),
                     exact=summarize(replay_groups(ordinary),route_profiles()),independent_targets=counts)

    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},replay=stats,
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/matching-sm10-lean.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
