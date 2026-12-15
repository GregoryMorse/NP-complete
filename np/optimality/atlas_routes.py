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
    ] + basis_components() + square_components() + cover_components() + set_components() + interface_components()


INTERFACES = {
    'capacity': (2, 'The X3C and threshold matching layouts both use 3k positions. The class reserves '
                 'space for k disjoint triples even when the particular input has no perfect matching.'),
    'conflicts': (3, 'Retain the indexed triples and their pairwise compatibility before imposing the '
                  'size bound. Each required conflict or clique edge is mandatory, including for no '
                  'instances. Vertex Cover uses the complementary witness.'),
    'colors': (3, 'Retain the domains and each local compatibility table. Every edge between overlapping '
               'domains is necessary. A shared color gives an explicit forbidden pair. All labeled '
               'colorings are preserved when disjoint-domain edges are removed.'),
    'costs': (4, 'Retain each city at the input of the zero/one TSP map. In the complete unsigned '
              'format both widths are one bit and the payload is n(n−1)/2 + 1. This also minimizes '
              'payload against layouts with additional cities.'),
    'amounts': (3, 'Fix the indexed coefficients and bound up to positive rational rescaling that leaves '
                'all entries integral. Dividing by the common gcd attains the smallest field widths and '
                'payload. The all-zero row uses divisor one. Knapsack has two independent scales.'),
    'triples': (2, 'Keep one representative of every triple up to permutation, also allowing a '
                'simultaneous sign reversal for NAE. Literal multiplicities inside each triple remain '
                'significant. The compiled row count is minimal and every assignment is preserved.'),
}


def interface_components():
    """Admit all six classes only after replay of every named program and boundary profile."""
    from np.research.atlas.interfaces import verify
    from .proof_reuse import current_focused_receipt

    report = current_focused_receipt(verify.RECEIPT, verify.DECLARATIONS)
    required = {*inputs(), 'research/atlas/interfaces/verify.py', 'research/atlas/basis/AtlasBasis.lean',
                *(f'research/atlas/interfaces/Atlas{name}.lean' for name in
                  ('Pairs', 'Scale', 'Amounts', 'Match', 'Colors', 'Prices', 'Triples', 'Interfaces'))}
    if not report or not required <= report['sha256'].keys():
        return []
    if any(set(a) - {'propext', 'Quot.sound', 'Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    rows = verify.entries()
    if Counter(r['class'] for r in rows) != {key: n for key, (n, _) in INTERFACES.items()}:
        return []
    plans, programs = verify.fixtures()
    if plans != report.get('plans') or len(plans) != len(rows) or any(len(p) != 3 for p in plans.values()):
        return []
    replay = report.get('replay', {})
    modes = verify.roster()
    count = Counter(modes[m]['class'] if m < 17 else 'scale_only' for m, _ in programs)
    if (replay.get('programs') != len(programs) or replay.get('source_candidates') != 89336
            or replay.get('target_candidates') != 117007 or replay.get('models') != 21720
            or replay.get('unsatisfiable') != 4048 or replay.get('multiple') != 3968
            or any(replay.get(k) != v for k, v in count.items())):
        return []
    return [dict(
        evidence='kernel_checked_component', verification=verify.RECEIPT, applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False, id='computed-interface-'+key,
        theorems=[*verify.FAMILY[key], 'NPFormal.AtlasPairs.counts'],
        scoped_route_cells=[dict(source=r['source'], target=r['target'], family=key,
                                 program=r['atlas_id']) for r in rows if r['class'] == key],
        scope=scope) for key, (_, scope) in INTERFACES.items()]


def set_components():
    """Require the four typed set maps, their shared minimum and the complete replay."""
    from np.research.atlas.sets import verify as sets
    from .proof_reuse import current_focused_receipt

    report = current_focused_receipt(sets.RECEIPT, sets.DECLARATIONS)
    required = {*inputs(), 'research/atlas/sets/verify.py', 'research/atlas/basis/AtlasBasis.lean',
                *(f'research/atlas/sets/Set{suffix}.lean' for suffix in ('Basis', 'Maps', 'Probes'))}
    if not report or not required <= report['sha256'].keys():
        return []
    if any(set(a) - {'propext', 'Quot.sound', 'Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    rows = sets.entries()
    if len(rows) != 10 or any(len(report.get('plans', {}).get(row['atlas_id'], ())) != 3 for row in rows):
        return []
    plans, programs = sets.fixtures()
    replay = report.get('replay', {})
    if (plans != report.get('plans') or replay.get('programs') != len(programs)
            or replay.get('words') != 94822 or replay.get('models') != 20184
            or replay.get('dropped_rows') != 19366 or replay.get('dropped_incidences') != 29382):
        return []
    return [dict(
        evidence='kernel_checked_component', verification=sets.RECEIPT, applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False, id='computed-set-obligations',
        theorems=list(sets.DECLARATIONS),
        scoped_route_cells=[dict(source=r['source'], target=r['target'], family=r['class'],
                                 program=r['atlas_id']) for r in rows],
        scope='Fix indexed choices and the signed bound when present. Require one-row justification '
              'in both directions after removing vacuous packing rows. Every surviving group is '
              'mandatory. Lean minimizes both requirements and incidences, and proves identity on '
              'witnesses for Set Cover, Hitting Set, Exact Cover and Set Packing.')]


def cover_components():
    """Require the complete alternating-search proof and every client replay."""
    from np.research.atlas.covers import verify as covers
    from .proof_reuse import current_focused_receipt

    report = current_focused_receipt(covers.RECEIPT, covers.DECLARATIONS)
    required = {*inputs(), 'research/atlas/covers/verify.py',
                *(f'research/atlas/covers/Cover{suffix}.lean' for suffix in
                  ('Search', 'Matching', 'Support', 'Layout', 'Tours', 'Walks', 'Table', 'Probes'))}
    if not report or not required <= report['sha256'].keys():
        return []
    if any(set(a) - {'propext', 'Quot.sound', 'Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    rows = covers.entries()
    if len(rows) != 25 or any(len(report.get('plans', {}).get(row['atlas_id'], ())) != 3 for row in rows):
        return []
    plans, programs, tables = covers.fixtures()
    replay = report.get('replay', {})
    if (plans != report.get('plans') or replay.get('programs') != len(programs)
            or replay.get('tables') != len(tables) or replay.get('words') != 1802569
            or replay.get('models') != 22758 or replay.get('matchings') != 52386
            or replay.get('covers_without_tours') != 2921):
        return []
    return [dict(
        evidence='kernel_checked_component', verification=covers.RECEIPT, applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False, id='computed-permutation-covers',
        theorems=list(covers.DECLARATIONS),
        scoped_route_cells=[dict(source=r['source'], target=r['target'], family=r['class'],
                                 program=r['atlas_id']) for r in rows],
        scope='Keep vertex labels, direction, path attachments and all permutation covers, including '
              'disconnected cycles. The union of supported physical edges is the unique least edge '
              'set in this class. Lean computes it, proves the alternating-cycle test for any perfect '
              'matching, and preserves canonical spanning witnesses. Longest walks require a spanning '
              'threshold. A comparison preserving only Hamiltonian solutions may admit fewer edges.')]


def square_components():
    """Only the named private-contact compiler has the stronger graph theorem."""
    from np.research.atlas.square import verify as square
    from .proof_reuse import current_focused_receipt

    report = current_focused_receipt(square.RECEIPT, square.DECLARATIONS)
    required = {*inputs(), 'research/atlas/square/verify.py',
                *(f'research/atlas/square/{module}.lean' for module in
                  ('ContactGuards', 'SquareMinimum', 'SquareCut', 'SquareBlock', 'SquarePlan', 'SquareProbes'))}
    if not report or not required <= report['sha256'].keys():
        return []
    if any(set(a) - {'propext', 'Quot.sound', 'Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    rows = square.entries()
    plans = report.get('plans', {})
    replay = report.get('replay', {})
    if (len(rows) != 49 or len(plans) != len(rows)
            or report.get('guards') != square.census()
            or set(plans) != {r['atlas_id'] for r in rows}
            or any(len(indices) != 3 for indices in plans.values())):
        return []
    cases = dict.fromkeys(square.examples())
    expected = {key: [] for key in plans}
    for r, p in square.terminal_inputs():
        cases.setdefault(p, None)
        expected[r['atlas_id']].append(p)
    index = {p: i for i, p in enumerate(cases)}
    if (plans != {k: [index[p] for p in ps] for k, ps in expected.items()}
            or replay.get('cases') != len(cases)
            or replay.get('trials') != sum(1 << p.nvars if p.nvars <= 4 else 2 for p in cases)
            or replay.get('projected') != 250 or replay.get('exhaustive') != 299
            or not all(replay.get(k) for k in ('roundtrips', 'projected_models', 'models', 'squares'))):
        return []
    return [dict(
        evidence='kernel_checked_component', verification=square.RECEIPT, applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False, id='computed-square-contacts',
        theorems=list(square.DECLARATIONS),
        scoped_route_cells=[dict(source=r['source'], target=r['target'], family=r['class'],
                                 program=r['atlas_id']) for r in rows],
        scope='Fix the CNF branches and normalized signed coefficients. Use one unit contact per '
              'weight unit, at most one direct edge per positive pair, and a private strict simple '
              'guard for each other contact. Both vertex and edge counts are minimal. Unit literals '
              'use private pins. Lean checks the graph, inverse witness maps and sizes. Sharing '
              'auxiliaries between contacts or changing the polynomial lies outside this class.')]


def basis_components():
    """Bind the two computed bases to the terminal stages that use them."""
    from np.research.atlas.basis import verify as basis
    from .proof_reuse import current_focused_receipt

    report = current_focused_receipt(basis.RECEIPT, basis.DECLARATIONS)
    if not report or not {*inputs(), 'research/atlas/basis/verify.py'} <= report['sha256'].keys():
        return []
    if any(set(a) - {'propext', 'Quot.sound', 'Classical.choice'}
           for a in report['audited_declarations'].values()):
        return []
    replay = report.get('replay', {})
    if (replay.get('conflict_profiles') != sum(1 for _ in basis.conflicts())
            or replay.get('conflict_words') != sum(1 << n for n, _ in basis.conflicts())
            or replay.get('star_profiles') != 17 or replay.get('star_words') != 1024):
        return []
    entries = basis.entries()
    plans = report.get('plans', {})
    if set(plans) != {r['atlas_id'] for r in entries}:
        return []
    cells = []
    for row in entries:
        bypass = int(row['source'] == 'steiner-tree' and row['target'] == '3sat')
        if plans[row['atlas_id']] != dict(kind=row['class'], profiles=3-bypass, bypass=bypass):
            return []
        cells.append(dict(source=row['source'], target=row['target'], family=row['class'],
                          program=row['atlas_id'], bypass_profiles=bypass))
    for linear, key, examples in [(False, 'profiles', basis.examples), (True, 'linear_profiles', basis.linear_examples)]:
        expected = sum(1 for _ in examples()) + sum(
            r['profiles'] for r in plans.values() if (r['kind'] == 'bounds') == linear)
        if report.get('replay', {}).get(key) != expected:
            return []
    common = dict(
        evidence='kernel_checked_component', verification=basis.RECEIPT, applicable_contracts=['exact'],
        full_primitive_optimality=False, full_route_optimality=False)
    def declarations(group):
        return [s for s in basis.DECLARATIONS if s.startswith(('NPFormal.AtlasBasis.', 'NPFormal.'+group+'.'))]
    return [dict(
        **common, id='computed-linear-bounds', theorems=declarations('AtlasLinear'),
        scoped_route_cells=[c for c in cells if c['family']=='bounds'],
        scope='Fix columns, oriented left sides and relations. Retain the tightest bound per '
              'oriented inequality and each distinct equality. The identity on Boolean assignments '
              'preserves counts and the computed tape minimizes rows and nonzero entries.'),
        dict(
        **common, id='computed-cnf-subsumption', theorems=declarations('AtlasCNF'),
        scoped_route_cells=[c for c in cells if c['family']!='bounds'],
        scope='Compute a subsumption basis on the same variable positions. Each side must justify '
              'each clause of the other by a single subclause after tautology removal. The size '
              'bounds cover clauses, literal occurrences, circuit gates and wires, QUBO variables '
              'and palette partition vertices. The separate Steiner star shortcut is excluded. '
              'The executable replay compares clause multisets and these six layout costs.'),
        dict(
        **common, id='computed-star-conflicts', theorems=declarations('AtlasConflict'),
        scoped_route_cells=[c for c in cells if c['bypass_profiles']],
        scope='When a Steiner star permits all subsets or at most one edge, keep one Boolean '
              'variable per edge and no helpers. Lean proves the pairwise conflict clauses minimize '
              'both clauses and literal occurrences over every equivalent CNF of arbitrary width. '
              'The star recognition and reduction to this Boolean condition are tested separately.')]
