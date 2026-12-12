"""Audit the binary partition compiler and its registry-matched exact routes."""

import json
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.lab import models, oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.hamiltonian_ports.verify_registered_sat_suffixes import LOCAL
from np.research.lean_checked_replay import checked_build
from np.routing import build_route, route_registry

from . import partition_cnf_routes as recipes
from .verify import capacity, graph_packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/clique-partition-binary-cnf-lean.json'
BRIDGES = tuple('NPFormal.'+name for name in (
    'ValuePrecedenceBits.compare_spec','ValuePrecedenceBits.bump_value','ValuePrecedenceBits.max_word',
    'ValuePrecedenceBits.different','ValuePrecedenceCircuit.lessEqual','ValuePrecedenceCircuit.bumpWires',
    'ValuePrecedenceCircuit.maximum','ValuePrecedenceCircuit.differences',
    'PartitionPrefix.valid_growth','PartitionPrefix.read_flatten','PartitionPrefix.flatten_read',
    'PartitionPrefix.rawCodec','PartitionBinaryPlan.domainGuard','PartitionBinaryPlan.runPrefix',
    'PartitionBinaryPlan.valid','PartitionBinaryWidth.compile_small','PartitionBinaryCNF.oneBlock',
    'PartitionBinaryCNF.edgelessCase','PartitionBinaryCNF.twoCodec','PartitionBinaryCNF.sat','PartitionBinaryCNF.three',
    'PartitionBinaryCNF.emitted_parameters',
))
MINIMA = tuple('NPFormal.PartitionBinaryMinima.'+name for name in (
    'exact_minimum','strict_minimum','strict_attained','two_blocks_attains','false_clause_minimum',
))
DIRECT_INPUTS = (
    'research/clique_partitions/partition_cnf_routes.py', 'research/clique_partitions/verify_partition_cnf.py',
    'encodings/partition_cnf.py', 'encodings/value_precedence.py', 'encodings/binary_domains.py',
    'encodings/logic.py', 'encodings/partition_sizes.py', 'encodings/recipe_sizes.py',
    'circuits.py', 'lab.py', 'solvers.py',
)


def image(build, originals):
    found = {w:build.encode(w) for w in originals}
    assert len(set(found.values())) == len(originals)
    assert all(build.target.accepts(out) and build.decode(out) == w for w,out in found.items())
    return found


def direct_profile(entry, p, observed, stats):
    build = build_reduction(entry['id'],p)
    target = build.target
    expected = evaluate_formula(formula_spec(entry),entry,p)
    assert expected == predict_parameters(entry,p) == target.parameters
    assert observed['id'] == entry['id'] and observed['source'] == graph_packet(p)
    assert observed['target'] == dict(n=target.nvars,clauses=list(map(list,target.clauses)))
    originals = set(oracle_models(p))
    found = image(build,originals)
    complete = set(models(target))
    assert complete == set(found.values())
    assert all(build.encode(build.decode(w)) == w for w in complete)
    if capacity(p)<=4096:
        assert sorted(observed['witnesses']) == sorted([list(w),list(out),list(w)] for w,out in found.items())
        stats['lean_pairs'] += len(found)
    else:
        assert not observed['witnesses']
        stats['lean_capped'] += 1
    stats['profiles'] += 1
    stats['positive' if originals else 'negative'] += 1
    stats['native_pairs'] += len(found)


def compare_free_targets(entries):
    examples = [p for p in recipes.fixtures(True) if p.threshold==2 and
                p.graph.nvertices*(p.graph.nvertices-1)==2*len(p.graph.edges)]
    checked = 0
    for p in examples:
        for key in entries:
            exact = build_reduction(key,p)
            n = p.graph.nvertices
            assert exact.target == CNF(n-1,())
            strict = set(models(CNF(n,())))
            original = set(oracle_models(p))
            assert len(strict)==2*len(original) and len(strict)>len(original)
            assert strict == {(tag,*exact.encode(w)) for w in original for tag in (False,True)}
            assert {exact.decode(bits[1:]) for bits in strict} == original
            checked += 1
    return checked


def route_profile(row, p, observed, stats):
    build = build_route(row['id'],p)
    assert count_factor(build) == 1
    assert observed['id'] == row['id'] and observed['source'] == graph_packet(p)
    assert observed['factors'] == [1]*len(row['steps'])
    originals = set(oracle_models(p))
    found = image(build,originals)
    assert sorted(observed['inverse']) == sorted([list(w),list(w)] for w in originals)
    params = build.target.parameters
    small = params['witness_bits']<=12 if 'witness_bits' in params else params.get('n_v',7)<=6
    if small:
        complete = set(models(build.target))
        assert complete == set(found.values())
        assert all(build.encode(build.decode(w)) == w for w in complete)
        stats['complete'] += 1
    stats['profiles'] += 1
    stats['positive' if originals else 'negative'] += 1
    stats['pairs'] += len(originals)


def main():
    memory = limit_memory(1450)
    definitions, catalogue = registry(), route_registry()
    routes = recipes.selected(definitions,catalogue)
    module, (prelude,calls), names, ids = recipes.generate(definitions,catalogue)
    declarations = [*BRIDGES,*MINIMA,*(f'NPFormal.{recipes.NAMESPACE}.{name}{tail}' for name in names
                              for tail in ('','_factor','_witnesses'))]
    entries = {row['id']:row for row in definitions['implementations']}
    base = dict(profiles=0,positive=0,negative=0)
    direct = dict(base,lean_pairs=0,native_pairs=0,lean_capped=0)
    composed = dict(base,pairs=0,complete=0)
    with checked_build(
        ROOT, modules=(*recipes.IMPORTS,*recipes.PROBE_IMPORTS),
        local_roots=(HERE,*(ROOT/'research'/p for p in ('hamiltonian_ports',*LOCAL))),
        inputs=(*DIRECT_INPUTS,'routes.json','reductions.json','routing.py','formulas.py'),
        receipts=('results/clique-partitions-lean.json','results/matching-ilp-lean.json'),
        namespace=recipes.NAMESPACE, generated=module, declarations=declarations,
    ) as (run, metadata):
        primitive_calls = [f'  PartitionBinaryProbes.direct "{key}" {str(entry["options"]["width_three"]).lower()} directInputs'
                           for key in recipes.STEPS for entry in (entries[key],)]
        examples = ((entries[key],p) for key in recipes.STEPS for p in recipes.fixtures(True))
        for observed,(entry,p) in zip(run(prelude,primitive_calls,1),examples,strict=True):
            direct_profile(entry,p,observed,direct)
        cases = ((row,p) for row in routes for p in recipes.route_fixtures(row))
        for observed,(row,p) in zip(run(prelude,calls,4),cases,strict=True):
            route_profile(row,p,observed,composed)
        cube_profiles = compare_free_targets(recipes.STEPS)
    report = dict(successful=True,routes=ids,route_steps={r['id']:r['steps'] for r in routes},
                  direct_variants=list(recipes.STEPS),replay=dict(direct=direct,routes=composed,strict_cube_profiles=cube_profiles),
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(report['replay'],flush=True)


if __name__ == '__main__':
    main()
