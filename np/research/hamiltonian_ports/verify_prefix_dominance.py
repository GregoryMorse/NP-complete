"""Audit the comparison with the registered SAT-to-3SAT cycle detour."""

import json

from np.graphs import cycles
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build
from np.routing import build_route

from .verify_registered_sat_suffixes import HERE, LOCAL, ROOT, RECEIPT as SUFFIX_RECEIPT, words
from .verify_sat_ports import lean_cnf


RECEIPT = 'results/sat-cycle-prefix-dominance-lean.json'
MODULE = 'SatCyclePrefixDominance'
NAME = 'SatCyclePrefixDominanceAudit'
PROOFS = tuple(f'NPFormal.{MODULE}.{field}' for field in (
    'bad_preserved', 'prefix_sizes', 'directed_excess', 'undirected_excess',
    'empty_prefix', 'direct_dominates_width_prefix',
))
PRELUDE = f"""import {NAME}
open Lean NPFormal SatCyclePrefixDominance SatCycleSuffixSizes

def check (_label : String) (f : CNF) : IO Unit := do
  let g := prefixed f
  let direct := ((SatPorts.exact false).map f).val.n
  let route := (SatCycleSuffixes.chainedOutput g).val.n
  let split := SatCycleSuffixProbes.splitEdges (exactOrder g) (SatPortProbes.graphEdges true true g)
  let shape := [direct,(SatPortProbes.graphEdges false true f).length,route,split.length]
  IO.println (toJson shape).compress
"""

CASES = (
    CNF(0,()), CNF(0,((),)), CNF(1,()), CNF(2,((1,),)),
    CNF(2,((1,),(-1,))), CNF(2,((1,2,-1),)),
    CNF(2,((1,2,1,-2),)), CNF(2,((1,1,-1,2),(2,-2,2,1,1))),
    CNF(2,((1,2,-1,2),())),
)


def main():
    memory = limit_memory(1450)
    stats = dict(profiles=0, strict=0, complete_targets=0, native_witnesses=0)
    with checked_build(
        ROOT, modules=(MODULE,'SatCycleSuffixProbes'), local_roots=(HERE,*(ROOT/'research'/p for p in LOCAL)),
        inputs=('research/hamiltonian_ports/verify_prefix_dominance.py',),
        receipts=(SUFFIX_RECEIPT,), namespace=NAME,
        generated=f'import {MODULE}\nimport SatCycleSuffixProbes\n', declarations=PROOFS,
    ) as (replay, metadata):
        calls = [f'  check "prefix profile {i}" ({lean_cnf(f)})' for i,f in enumerate(CASES)]
        for (nv,ne,mv,me), f in zip(replay(PRELUDE,calls,3),CASES,strict=True):
            direct = build_reduction('H06-sat',f)
            route = build_route('CREF-sat-3sat-dhc-uhc',f)
            assert (nv,ne) == (direct.target.nvertices,len(direct.target.edges))
            assert (mv,me) == (route.target.nvertices,len(route.target.edges))
            assert nv <= mv and ne <= me
            if f.clauses and all(f.clauses):
                helpers = sum(max(0,len(row)-3) for row in f.clauses)
                assert (mv-nv,me-ne) == (477*helpers,648*helpers)
            stats['strict'] += nv<mv and ne<me
            source = set(words(f))
            for reduced in (direct,route):
                actual = set(cycles(reduced.target))
                assert actual == {reduced.encode(w) for w in source}
                assert {reduced.decode(w) for w in actual} == source
                stats['native_witnesses'] += len(actual)
                stats['complete_targets'] += 1
            stats['profiles'] += 1
        assert stats['strict'] > 0
    result = dict(successful=True,replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
