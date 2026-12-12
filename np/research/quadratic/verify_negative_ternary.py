"""Verify the exact helper-phase alternative and its fixed-layout payload bound."""

import json
from itertools import product
from pathlib import Path

from np.classic import signed_bits
from np.families.quadratic import QUBO
from np.formal.check_csp_routes import bits
from np.formal.check_numeric_ilp import strict_equal
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'AuditedNegativeTernaryQubo'
DECLARATIONS = tuple('NPFormal.NegativeTernaryQubo.' + name for name in (
    'layout_value','layout_accepts','witnesses','payload_lower','attained',
))
PRELUDE = '''import NegativeTernaryQubo
import SatQuadraticParameters
open Lean NPFormal NegativeTernaryQubo

def signedTernaryProfile (flip : Bool) (u : Weights) : Json :=
  let q := layout flip u
  Json.mkObj [("parameters",SatQuadraticParameters.packet q),
    ("energy",toJson ((List.range 16).map (fun i => QuadraticBridge.value q (fun v => i.testBit v.val))))]

def auditTernaryPhase (_ : String) (u : Weights) : IO Unit :=
  IO.println (Json.arr #[signedTernaryProfile false u,signedTernaryProfile true u]).compress
'''


def layout(weights, complemented):
    a,b,g,t = weights
    if complemented:
        linear = (0,0,0,a+b+g)
        pairs = ((0,1,g),(0,3,-a-g),(1,3,-b-g),(2,3,t))
        constant = 0
    else:
        linear = (-a-g,-b-g,t,-a-b-g)
        pairs = ((0,1,g),(0,3,a+g),(1,3,b+g),(2,3,-t))
        constant = a+b+g
    width = signed_bits((*linear, *(value for _,_,value in pairs)))
    return QUBO(4,linear,pairs,constant,0,width,signed_bits((constant,)),1)


def profile(source, weights, complemented):
    target = layout(weights,complemented)
    original_words = {w for w in product((False,True),repeat=3) if source.accepts(w)}
    images = {w+((w[0] and w[1]) == complemented,) for w in original_words}
    worlds = [bits(i,4) for i in range(16)]
    accepted = {w for w in worlds if target.accepts(w)}
    assert accepted == images and len(accepted) == len(original_words) == 7
    assert {w[:3] for w in accepted} == original_words
    return dict(parameters=target.parameters, energy=[target.value(w) for w in worlds])


def main():
    memory = limit_memory(1450)
    source = CNF(3,((-1,-2,-3),))
    trials = list(product(range(1,4),repeat=4))
    default = (1,1,1,1)
    assert layout(default,False) == build_reduction('C04-3sat',source).target
    assert [layout(default,flip).parameters['integer_payload_bits'] for flip in (False,True)] == [28,26]
    calls = [f'  auditTernaryPhase "{i}" ⟨{a},{b},{g},{t},by decide,by decide,by decide,by decide⟩'
             for i,(a,b,g,t) in enumerate(trials)]
    with checked_build(
        ROOT, modules=('NegativeTernaryQubo','SatQuadraticParameters'), local_roots=(HERE,),
        inputs=('research/quadratic/verify_negative_ternary.py',),
        receipts=('results/sat-qubo-normalization-lean.json',),
        namespace=NAME, generated='import NegativeTernaryQubo\n', declarations=DECLARATIONS,
    ) as (replay, metadata):
        for observed,weights in zip(replay(PRELUDE,calls,16),trials,strict=True):
            strict_equal(observed,[profile(source,weights,flip) for flip in (False,True)])
    report = dict(successful=True,profiles=2*len(trials),assignments=32*len(trials),memory=memory,
                  peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/'results/negative-ternary-qubo-lean.json').write_text(
        json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(f'{2*len(trials)} complete target inventories',flush=True)


if __name__ == '__main__':
    main()
