"""Exhaustive independent recognition/reference checks for the production frontend."""
from dataclasses import asdict
from itertools import product
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT.parent))


from np.encodings.weighted_rows import RowKind, classify_row


def clause_truth(clause, worlds):
    return tuple(any(w[abs(lit)-1] == (lit > 0) for lit in clause) for w in worlds)


def selftest():
    from np.optimality.memory import limit_memory, peak_memory
    from np.classic import BinaryILP, ilp_to_cnf, signed_bits
    from np.encodings.ilp_polarity import complement_variables, flip_mask
    limit_memory(1000)
    started = time.monotonic()
    counts = dict(rows=0, worlds=0, true=0, false=0, clause=0, general=0, reduced_support=0)
    for n in range(5):
        worlds = tuple(product((False,True),repeat=n))
        library = {tuple(True for _ in worlds)}
        for states in product((-1,0,1),repeat=n):
            clause = tuple(s*(i+1) for i,s in enumerate(states) if s)
            library.add(clause_truth(clause,worlds))
        for row in product(range(-3,4),repeat=n):
            lo = sum(a for a in row if a < 0); hi = sum(a for a in row if a > 0)
            for rhs in range(lo-1,hi+2):
                found = classify_row(row,rhs)
                actual = tuple(sum(a*b for a,b in zip(row,w)) <= rhs for w in worlds)
                predicted = (tuple(True for _ in worlds) if found.kind == 'true' else
                             tuple(False for _ in worlds) if found.kind == 'false' else
                             clause_truth(found.clause,worlds) if found.kind == 'clause' else None)
                if predicted is None:
                    assert actual not in library, (row,rhs,'missed a clause')
                else:
                    assert actual == predicted, (row,rhs,'wrong recognition')
                counts['rows'] += 1; counts['worlds'] += len(worlds); counts[found.kind] += 1
                counts['reduced_support'] += found.kind == 'clause' and len(found.clause) < sum(a != 0 for a in row)
    commutations = encoded_models = 0
    for n in range(3):
        for row in product(range(-2,3),repeat=n):
            lo = sum(a for a in row if a < 0); hi = sum(a for a in row if a > 0)
            for rhs in range(lo-1,hi+2):
                p = BinaryILP(n,(row,),(rhs,),signed_bits(row),signed_bits((rhs,)))
                for mask in product((False,True),repeat=n):
                    q = complement_variables(p,mask)
                    assert sum(map(abs,row)) == sum(map(abs,q.matrix[0]))
                    old_bound = rhs+sum(-a for a in row if a < 0)
                    new_bound = q.rhs[0]+sum(-a for a in q.matrix[0] if a < 0)
                    assert old_bound == new_bound
                    for three in (False,True):
                        a,b = ilp_to_cnf(p,width_three=three,encoding='arithmetic'),ilp_to_cnf(q,width_three=three,encoding='arithmetic')
                        def rename(lit):
                            return -lit if abs(lit) <= n and mask[abs(lit)-1] else lit
                        assert tuple(tuple(rename(lit) for lit in cl) for cl in a.target.clauses) == b.target.clauses
                        assert a.target.parameters == b.target.parameters
                        for w in product((False,True),repeat=n):
                            if p.accepts(w):
                                image = a.encode(w)
                                expected = flip_mask(image[:n],mask)+image[n:]
                                assert b.encode(flip_mask(w,mask)) == expected
                                encoded_models += 1
                        commutations += 1
    examples = []
    for row,rhs in [((-1,-1,-1),-1),((1,1),1),((100,1),1),((1,1,1),1)]:
        found = classify_row(row,rhs)
        legacy = ilp_to_cnf(BinaryILP(len(row),(row,),(rhs,),signed_bits(row),signed_bits((rhs,))),encoding='arithmetic').target
        examples.append(dict(row=row,rhs=rhs,recognition=asdict(found),legacy_parameters=legacy.parameters,
            retained_direct_parameters=dict(n=len(row),m=1,L=len(found.clause)) if found.kind == 'clause' else None))
    report = dict(successful=True,scope='Exhaustive production-classifier recognition and legacy arithmetic commutation; universal proof scope is recorded in ../../ILP_CNF.md.',
                  coefficient_range=[-3,3],max_variables=4,counts=counts,legacy_commutations=commutations,
                  valid_source_image_comparisons=encoded_models,examples=examples,elapsed_seconds=time.monotonic()-started,
                  peak_job_commit_bytes=peak_memory(),memory_limit_bytes=1000000000,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependencies_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in
                    ('encodings/weighted_rows.py','encodings/full_adder.py','encodings/cell_inputs.py','encodings/functional.py','transforms/ilp_cnf.py','classic.py','circuits.py')},novelty='unestablished; elementary argument and prior-art comparison pending')
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k != 'examples'},indent=2))
    return report


if __name__ == '__main__':
    selftest()
