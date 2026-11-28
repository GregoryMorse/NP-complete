"""Replayable finite cores of the written isolated-OR4 size theorem.

The unbounded-variable bridge uses support compression: unused bits multiply
counts by a power of two, which is coprime to 15. See or4_reencoding.md.
No solver, floating-point objective, or search cutoff is trusted.
"""
from itertools import combinations_with_replacement, product
from np.optimality.cnf_spectra import clauses, masks

from np.model import CNF
from np.research.or4_reencoding import TARGET


def certificate():
    rows = tuple(clauses(6))
    truth = masks(6, rows)
    full = (1 << 64)-1
    spectra = {64}
    pair_formulas = 1
    for mask in truth:
        spectra.add(mask.bit_count())
        pair_formulas += 1
    for a, b in combinations_with_replacement(truth, 2):
        spectra.add((a & b).bit_count())
        pair_formulas += 1
    if any(c > 0 and c % 15 == 0 for c in spectra):
        raise AssertionError('two-clause lower bound failed')
    signatures = []
    for a, b in product(range(4), repeat=2):
        for overlap in range(min(a, b)+1):
            union = a+b-overlap
            for compatible in ((True,) if overlap == 0 else (False, True)):
                count = 2**union-2**(union-a)-2**(union-b)+int(compatible)
                if count < 0 or count > 0 and count % 15 == 0:
                    raise AssertionError('arithmetic clause signature failed')
                signatures.append((a, b, overlap, compatible, count))
    library = tuple(row for row in clauses(5) if row)
    truth = masks(5, library)
    literal_spectrum = set()
    literal_formulas = 0

    def visit(start, remaining, model_mask):
        nonlocal literal_formulas
        literal_formulas += 1
        literal_spectrum.add(model_mask.bit_count())
        for i in range(start, len(library)):
            cost = len(library[i])
            if cost <= remaining:
                visit(i, remaining-cost, model_mask & truth[i])

    visit(0, 5, (1 << 32)-1)
    if any(c > 0 and c % 15 == 0 for c in literal_spectrum):
        raise AssertionError('five-occurrence lower bound failed')
    exact = sum(TARGET.accepts(tuple(bool(u & (1 << i)) for i in range(5))) for u in range(32))
    strict = CNF(6, TARGET.clauses)
    larger = sum(strict.accepts(tuple(bool(u & (1 << i)) for i in range(6))) for u in range(64))
    if (exact, larger) != (15, 30):
        raise AssertionError('attainment failed')
    return dict(schema_version=1, scope='isolated OR4, unrestricted recoding, width <= 3 CNF',
                exact_minimum=dict(variables=5, clauses=3, literals=6, target_count=exact),
                strict_division_minimum=dict(variables=6, clauses=3, literals=6, factor=2, target_count=larger),
                decision_minimum=dict(variables=0, clauses=0, literals=0, target_count=1),
                two_clause_core=dict(declared_variables=6, normalized_clauses=len(rows),
                                     formulas=pair_formulas, count_spectrum=sorted(spectra)),
                five_occurrence_core=dict(declared_variables=5, normalized_nonempty_clauses=len(library),
                                          formulas=literal_formulas, count_spectrum=sorted(literal_spectrum)),
                pair_signatures=signatures,
                semantic_bridge='written support/normalization argument, not yet a full Lean theorem',
                global_grid_optimality=False)


if __name__ == '__main__':
    import json
    from pathlib import Path
    result = certificate()
    destination = Path(__file__).with_suffix('.json')
    destination.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({key:value for key, value in result.items() if key != 'pair_signatures'}, indent=2))
