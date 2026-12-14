"""Admit the focused route results only against the audited raw inputs."""
from collections import Counter

from np.research.atlas.portfolio import DIAGONAL, PORTFOLIO, frontier, roster
from np.research.atlas.raw import classify
from np.research.atlas.verify import DECLARATIONS, RECEIPT, inputs


def components(data):
    from .proof_reuse import current_focused_receipt
    from np.registry import registry
    report = current_focused_receipt(RECEIPT, DECLARATIONS)
    if not report or data != registry() or not set(inputs()) <= report['sha256'].keys():
        return []
    if any(set(a)-{'propext','Quot.sound','Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    ids = data['frontier']['implemented_problem_ids']
    stored = report['plans']
    plans = dict(roster(data))
    if (len(stored) != len(plans) or len(plans) != 390 or len(ids) != 50 or
            len(set((row['source'],row['target']) for row in stored)) != len(plans)):
        return []
    cells = []
    for row in stored:
        pair = row['source'],row['target']
        paths = plans.get(pair)
        if (not paths or tuple(map(tuple,row['paths'])) != tuple(paths)
                or len(row['profiles']) != 3):
            return []
        for profile in row['profiles']:
            if len(profile['costs']) != len(paths) or profile['keep'] != frontier(profile['costs']):
                return []
        cells.append(dict(source=pair[0],target=pair[1],programs=len(paths)))
    raw = classify(data)
    if (raw != report['raw']['gaps'] or Counter(r['status'] for r in raw)!=report['raw']['counts']
            or report['replay']['priced'] != 3*sum(map(len,plans.values()))
            or report['replay']['identities'] != 2*len(ids)):
        return []
    common = dict(evidence='kernel_checked_component',verification=RECEIPT,
                  full_primitive_optimality=False,full_route_optimality=False)
    return [
        dict(**common,id=DIAGONAL,applicable_contracts=['decision','exact'],
             theorems=[d for d in DECLARATIONS if '.AtlasIdentity.' in d],
             scoped_route_cells=[dict(source=s,target=s) for s in ids],
             scope='Retain distinct positions of every counted kind. Identity attains each '
                   'coordinate simultaneously. Simplifications that discard positions are outside this class.'),
        dict(**common,id=PORTFOLIO,applicable_contracts=['exact'],
             theorems=[d for d in DECLARATIONS if '.RoutePortfolio.' in d],
             scoped_route_cells=cells,programs=sum(map(len,plans.values())),
             scope='For each input compare all shortest certified exact paths, all direct and two-step '
                   'paths, approved exact compositions and the listed alternatives. Minimize final and '
                   'cumulative compact JSON bytes. Ties remain eligible. Lean verifies bounded search, '
                   'Pareto filtering and exact selection given valid prices and bijections. Python replay '
                   'checks the roster and three profiles per pair. This is a finite portfolio optimum.'),
        dict(**common,id='raw-endpoint-obstructions',applicable_contracts=['exact'],
             theorems=[d for d in DECLARATIONS if '.RawCounts.' in d or 'no_bool_equiv' in d],
             raw_gaps=raw,scope='Raw coloring and NAE count obstructions. Lean checks the fixed palette '
                   'exclusion, involutions and readout arithmetic. The complexity implications for the '
                   'variable palette are mathematical arguments, not unconditional exclusions.'),
    ]
