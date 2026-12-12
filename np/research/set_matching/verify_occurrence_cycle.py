"""Check the occurrence permutation used by the registered SM10 layouts."""

import json
from pathlib import Path

from np.families.boolean import TripleFormula
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMESPACE = 'MatchingOccurrenceAudit'
DECLARATIONS = tuple('NPFormal.MatchingOccurrenceCycle.' + name for name in (
    'read_locate', 'locate_read', 'next_previous', 'previous_next', 'owner_next',
    'cycle_constant', 'closed_consistency', 'closed_extract', 'extract_roundtrip',
))
PROBE = """
import MatchingOccurrenceAudit
import Lean.Data.Json.FromToJson.Basic
open Lean NPFormal.MatchingOccurrenceCycle

def probe (n : Nat) (owners : List (Fin n)) : IO Unit := do
  let owner := owners.get
  let forward := (List.finRange owners.length).map (fun i => (next owner i).val)
  let backward := (List.finRange owners.length).map (fun i => (previous owner i).val)
  let first := (List.finRange n).map (fun v => ((occurrences owner v).head?).map Fin.val)
  IO.println (Json.mkObj [("next",toJson forward),("previous",toJson backward),("first",toJson first)]).compress
"""


def cases():
    tapes = [(0,()), (3,()), (1,((1,1,1),)), (3,((1,2,3),)),
             (4,((4,2,4),(1,2,1))), (3,((1,2,2),(2,3,1),(3,3,2)))]
    for domain in ('1-in-3sat','positive-1-in-3sat'):
        for n, tape in tapes:
            if domain == '1-in-3sat':
                tape = tuple((a,-b,c) for a,b,c in tape)
            yield TripleFormula(n,tape,domain)


def expected(p, owners):
    identifier = 'SM10-' + p.kind
    target = build_reduction(identifier,p).target
    forward = []
    for i in range(len(owners)):
        assert target.triples[2*i][2] == i
        forward.append(target.triples[2*i+1][2])
    inverse = [0]*len(owners)
    assert sorted(forward) == list(range(len(owners)))
    for i,j in enumerate(forward):
        inverse[j] = i
        assert owners[i] == owners[j]
    first = [next((i for i,v in enumerate(owners) if v == j),None) for j in range(p.nvars)]
    return {'next':forward,'previous':inverse,'first':first}


def main():
    memory = limit_memory(1050)
    calls, reference = [], []
    for p in cases():
        owners = [abs(lit)-1 for row in p.clauses for lit in row]
        calls.append(f'  probe {p.nvars} {owners}')
        reference.append(expected(p, owners))
    with checked_build(
        ROOT, modules=('MatchingOccurrenceCycle',), local_roots=(HERE,),
        inputs=('research/set_matching/verify_occurrence_cycle.py','reductions.json',
                'transforms/set_matching.py','families/boolean.py'),
        receipts=(), namespace=NAMESPACE, generated='import MatchingOccurrenceCycle\n',
        declarations=DECLARATIONS,
    ) as (replay, metadata):
        observed = replay(PROBE, calls, 6)
        assert observed == reference
    report = dict(successful=True,profiles=len(reference),links=sum(len(r['next']) for r in reference),
                  memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/matching-occurrence-cycle-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f"Checked {report['profiles']} layouts and {report['links']} occurrence links",flush=True)


if __name__ == '__main__':
    main()
