"""Replay the eight registered SAT-to-cycle primitives through the Lean compiler."""

from itertools import product
import json
from math import prod

from np.formulas import predict_parameters
from np.graphs import cycles
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction, registry
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.lean_checked_replay import checked_build
from np.model import CNF

from .verify import HERE, PRIMITIVES, ROOT, matches, production_cases


NAME = 'SatPortCompilerAudit'
RECEIPT = 'results/sat-hamiltonian-lean.json'
WITNESS_VERTEX_CAP = 100
PROOFS = tuple(f'NPFormal.{module}.{decl}' for module,names in (
    ('PortGraph',('rowLayout','clauseLayout','mandatory_slot_missing','coverage','emitNumbered_iff')),
    ('PortNumbering',('labelsEquiv','numbered_iff','decodeBits_eq','skeleton_entrance','exact','decision')),
    ('PortTape',('readSlot_coordinate','readSlot_injective','readSlot_surjective','clause_exact','clauses_decision')),
    ('PortGraphs',('sparse_correct','graphWitnesses','exact','decision')),
    ('SatPortClauses',('triples_exact','pinsFirst','exactInputWitnesses')),
    ('SatPorts',('exact','exactThree','decision')),
) for decl in names)


def bits_code(bits):
    return sum(1 << i for i,b in enumerate(bits) if b)


def expected(built, entry, mandatory):
    source,target = built.source,built.target
    meta = built.metadata or {}
    found = sorted(cycles(target))
    assert len(set(found)) == len(found)
    assert predict_parameters(entry,source) == target.parameters
    words = sorted(bits for bits in product((False,True),repeat=source.nvars) if source.accepts(bits))
    assert {built.decode(w) for w in found} == set(words)
    if source.nvars and all(source.clauses):
        layout = {'row_order':list(meta['row_order']),
                  'constraints':[list(c) for c in (meta['constraints'] if mandatory else source.clauses)]}
    else:
        layout = None
    if mandatory:
        forward = sorted([bits_code(w),list(built.encode(w)),bits_code(w)] for w in words)
        assert {tuple(row[1]) for row in forward} == set(found) and len(forward) == len(found)
        assert all(built.encode(built.decode(w)) == w for w in found)
    else:
        assert sum(prod(matches(dict(enumerate(w,1)),source.clauses)) for w in words) == len(found)
        forward = []
    packet = dict(n=target.nvertices,edges=[list(e) for e in target.edges],layout=layout,
                  witnesses=forward if target.nvertices <= WITNESS_VERTEX_CAP else [])
    return packet,len(found),len(words)


def profiles():
    entries = {row['id']:row for row in registry()['implementations']}
    for key in PRIMITIVES:
        mandatory = 'D' not in key
        for case in (*production_cases(),CNF(1,((1,),)),CNF(1,((-1,),))):
            if key.endswith('3sat') and not case.is_3cnf:
                continue
            built = build_reduction(key,case)
            packet,found,count = expected(built,entries[key],mandatory)
            direct = str(built.target.directed).lower()
            exact = str(mandatory).lower()
            check_words = str(built.target.nvertices <= WITNESS_VERTEX_CAP).lower()
            args = f'({direct},{exact},{check_words},{lean_cnf(case)})'
            yield key,args,packet,found,count


def main():
    memory = limit_memory(1450)
    package = ROOT/'research'
    support = ('hamiltonian_guarded_ports','exact_one_reverse','nae_reverse','triples')
    with checked_build(ROOT,modules=('SatPortInventories',),local_roots=(HERE,*(package/p for p in support)),
                       inputs=('research/hamiltonian_ports/verify_sat_ports.py','registry.py','reductions.json',
                               'formulas.py','classic_sizes.py','families/boolean_gadgets.py'),
                       receipts=('results/hamiltonian-guarded-ports-lean.json','results/exact-one-terminals-lean.json'),
                       namespace=NAME,generated='import SatPortInventories\n',declarations=PROOFS) as (replay,metadata):
        records = list(profiles())
        stats = dict(profiles=0,complete_python_targets=0,lean_witness_profiles=0,lean_forward_pairs=0,
                     target_cycles=0,strict_profiles=0,lean_witness_vertex_cap=WITNESS_VERTEX_CAP,
                     exact_primitives=sorted(k for k in PRIMITIVES if 'D' not in k),
                     decision_primitives=sorted(k for k in PRIMITIVES if 'D' in k))
        for start in range(0,len(records),5):
            batch = records[start:start+5]
            row = ','.join(r[1] for r in batch)
            actual, = replay(f'import {NAME}\nopen NPFormal.SatPortInventories\n',
                             [f'  batch "SAT ports {start}" [{row}]'],1)
            for result, (key,_,packet,found,count) in zip(actual,batch,strict=True):
                result['edges'].sort()
                result['witnesses'].sort()
                assert result == packet,(key,result['n'],packet['n'])
                stats['profiles'] += 1
                stats['complete_python_targets'] += 1
                stats['lean_witness_profiles'] += 'D' not in key and packet['n']<=WITNESS_VERTEX_CAP
                stats['lean_forward_pairs'] += len(packet['witnesses'])
                stats['target_cycles'] += found
                stats['strict_profiles'] += found>count
        assert stats['strict_profiles']>0
    report = dict(successful=True,replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
