"""Index the existing Lean audits without upgrading a component to a route proof."""

from collections import defaultdict
from pathlib import Path
import json
import re

NP = Path(__file__).resolve().parents[1]
NAME = r"[\w'.]+"
BLOCK = re.compile(rf"^(namespace|section|end)(?:\s+({NAME}))?\s*(?:--.*)?$")
DECL = re.compile(rf"^(?:@\[.*?\]\s*)*(?:(?:noncomputable|protected|private)\s+)*"
                  rf"(theorem|lemma|def|abbrev|structure|inductive)\s+({NAME})")
PRIORITY = re.compile(r"optim|attain|minimum|lower|least|sharp|domin|frontier|bound|tight|_min\b", re.I)


def declarations():
    """Find source anchors for names already recorded by the Lean checks.

    This is just a source locator. Only use unambiguous, fully qualified names.
    The manifest supplies the proof status.
    """
    found = defaultdict(list)
    for folder in (NP / 'formal' / 'NPFormal', NP / 'research'):
        for file in sorted(folder.rglob('*.lean')):
            stack = []
            path = file.relative_to(NP).as_posix()
            for line, text in enumerate(file.read_text(encoding='utf-8-sig').splitlines(), 1):
                text = text.strip()
                block = BLOCK.fullmatch(text)
                if block:
                    tag, name = block.groups()
                    if tag == 'end':
                        if stack:
                            stack.pop()
                    else:
                        stack.append(name if tag == 'namespace' else '')
                    continue
                decl = DECL.match(text)
                if decl:
                    kind, name = decl.groups()
                    full = '.'.join(x for x in [*stack, name] if x)
                    found[full].append((path, line, kind))
    # Some research modules are mirrored under NPFormal with different
    # imports. Prefer that copy when both files have the same declaration.
    result = {}
    for name, matches in found.items():
        formal = [m for m in matches if m[0].startswith('formal/')]
        if len(matches) == 1:
            result[name] = matches[0]
        elif len(formal) == 1 and len({Path(m[0]).name for m in matches}) == 1:
            result[name] = formal[0]
    return result


def proof_links(component, anchors):
    names = component.get('theorems') or component['lean_theorems']
    resolved = [name for name in names if name in anchors]
    resolved.sort(key=lambda name: (anchors[name][2] not in ('theorem', 'lemma'),
                                    not PRIORITY.search(name.split('.')[-1])))
    # Surface a range of files even when generated route families have hundreds
    # of declarations. The linked report retains the complete declaration list.
    by_file = {}
    for name in resolved:
        by_file.setdefault(anchors[name][0], name)
    optima = [name for name in resolved if name.endswith(('_size_optimum', '.optimal', '.minimum'))]
    preferred = [name for name in resolved if name in (
        'NPFormal.AtlasMatch.capacity', 'NPFormal.AtlasMatch.reservation', 'NPFormal.AtlasMatch.capacity_counts',
        'NPFormal.AtlasMatch.edge', 'NPFormal.AtlasMatch.minimum', 'NPFormal.AtlasMatch.counts',
        'NPFormal.AtlasColors.minimum', 'NPFormal.AtlasColors.gm02_minimum', 'NPFormal.AtlasColors.gm03_minimum',
        'NPFormal.AtlasColors.raw_minimum', 'NPFormal.AtlasColors.valid', 'NPFormal.AtlasColors.fixed_valid',
        'NPFormal.AtlasPrices.minimum', 'NPFormal.AtlasPrices.equality', 'NPFormal.AtlasPrices.counts',
        'NPFormal.AtlasScale.multiples', 'NPFormal.AtlasScale.primitive', 'NPFormal.AtlasScale.minimum',
        'NPFormal.AtlasAmounts.sum_minimum', 'NPFormal.AtlasAmounts.partition_minimum',
        'NPFormal.AtlasAmounts.knapsack_minimum', 'NPFormal.AtlasAmounts.sum_valid',
        'NPFormal.AtlasAmounts.partition_valid', 'NPFormal.AtlasAmounts.knapsack_valid',
        'NPFormal.AtlasTriples.minimum', 'NPFormal.AtlasTriples.semantics', 'NPFormal.AtlasTriples.valid',
        'NPFormal.SetBasis.mandatory', 'NPFormal.SetMaps.minimum', 'NPFormal.SetMaps.counts',
        'NPFormal.SetMaps.covered', 'NPFormal.SetMaps.hit', 'NPFormal.SetMaps.unique_hit',
        'NPFormal.SetMaps.conflicts', 'NPFormal.SetMaps.packed', 'NPFormal.SetMaps.output',
        'NPFormal.CoverSupport.alternating_iff', 'NPFormal.CoverMatching.complete',
        'NPFormal.CoverLayout.least', 'NPFormal.CoverTable.optimum',
        'NPFormal.CoverWalks.counts', 'NPFormal.CoverTours.tour',
        'NPFormal.ContactGuards.minimum', 'NPFormal.SquareMinimum.optimum',
        'NPFormal.SquareMinimum.feasible', 'NPFormal.SquareCut.counts',
        'NPFormal.SquareBlock.exact_block', 'NPFormal.SquarePlan.dimensions',
        'NPFormal.AtlasCNF.size_minimum', 'NPFormal.AtlasCNF.frontend_minima',
        'NPFormal.AtlasCNF.satisfied', 'NPFormal.AtlasCNF.counts',
        'NPFormal.AtlasConflict.amo_minimum', 'NPFormal.AtlasConflict.minimum',
        'NPFormal.AtlasConflict.correct', 'NPFormal.AtlasConflict.attained',
        'NPFormal.AtlasLinear.minima', 'NPFormal.AtlasLinear.exactPB', 'NPFormal.AtlasLinear.exactILP')]
    chosen = dict.fromkeys([*preferred, *optima[:4], *by_file.values(), *resolved])
    return [[name, *anchors[name][:2]] for name in list(chosen)[:10]]


def projection_example(route, nodes, component):
    """Match the four-port lower bound to the displayed instance, by truth table."""
    from np.lab import oracle_models
    from np.testing.fixtures import decode_instance

    if route['id'] not in ('R02P', 'R02D'):
        return None
    kind = 'exact' if route['counting'] == 'bijective' else 'decision'
    trace = route['examples']['wide']
    p, q = (decode_instance(json.loads(nodes[i]['instance'])) for i in trace['path'])
    if (p.nvars != 4 or len(p.clauses) != 1 or len(p.clauses[0]) != 4
            or set(map(abs, p.clauses[0])) != {1, 2, 3, 4} or not q.is_3cnf):
        return None
    cost = [q.nvars, len(q.clauses), sum(map(len, q.clauses))]
    if cost != component['lower_bounds'][kind]:
        return None
    outputs = [w[:4] for w in oracle_models(q)]
    if set(outputs) != set(oracle_models(p)) or (kind == 'exact' and len(outputs) != 15):
        raise AssertionError('four-port projection changed')
    return dict(example='wide', cost=cost, theorem=kind+'_size_optimum')


def evidence(atlas, routes, nodes, terminal):
    """Keep ordered-pair, named comparison and primitive evidence distinct."""
    from np.research.atlas.scopes import FAMILIES
    from np.research.hamiltonian_ports.tiny import check_three
    from np.testing.fixtures import decode_instance

    anchors = declarations()
    records, related = {}, defaultdict(list)
    cells = {(c['source'], c['target']): c for c in atlas['cells']}
    steps = {p['id']: p['lean_scoped_components'] for p in atlas['primitives']}
    plans = defaultdict(list)
    portfolios = {}
    bases = defaultdict(list)
    components = {c['id']: c for c in atlas['shared_formal_components']['components']}
    for c in components.values():
        if c['evidence'] != 'kernel_checked_component':
            continue
        key = c['id']
        links = proof_links(c, anchors)
        if c.get('scoped_route_cells') and not links:
            raise ValueError(f'no Lean source for {key}')
        report = c.get('verification')
        if report and not json.loads((NP / report).read_bytes())['successful']:
            raise ValueError(f'unsuccessful audit for {key}')
        records[key] = dict(scope=c['scope'], contracts=c['applicable_contracts'],
                            links=links, report=report,
                            localBound=bool(c.get('lower_bounds') or any(
                                c[k] and ('optimal' in k or 'minimum_proved' in k)
                                for k in c)))
        for route_id in c.get('registered_suffix_consumers', []):
            related[route_id].append(key)
        for plan in c.get('witness_width_plans', []):
            plans[plan['source'], plan['target']].append((key, plan['steps']))
        if key.startswith('computed-') and c.get('scoped_route_cells'):
            for cell in c['scoped_route_cells']:
                bases[cell['program']].append((cell, key))
        if key == 'exact-route-portfolio':
            for row in json.loads((NP / report).read_bytes())['plans']:
                portfolios[row['source'],row['target']] = row['paths']

    # A registry ID in a comparison may denote a baseline, not its minimizer.
    finals = {r['id']: r for r in terminal['plans']}
    # Only the asserted two-input OR with its literal ports unchanged
    # qualifies for the separate projection minimum.
    indexed = []
    for r in routes:
        pair = r['source'], r['target']
        cell = cells.get(pair, {})
        scope = cell.get('lean_scoped_route_components', [])
        matched = [k for k in related[r['id']] if k in scope]
        if r['id'].startswith('AT-choice-') and 'first-true-subset-choices' in scope:
            matched.append('first-true-subset-choices')
        matched += [k for k, path in plans[pair] if path == r['steps'] and k in scope]
        attained = projection_example(r, nodes, components['or4-projection-helpers'])
        identity = pair[0] == pair[1] and (not r['steps'] or r['steps'] in (
            ['R01-sat'], ['R01-3sat'], ['H00-dhc'], ['H00-uhc']))
        if identity:
            if 'retained-identity' in scope:
                matched.append('retained-identity')
            for t in r['examples'].values():
                if t['path'][0] != t['path'][-1]:
                    raise AssertionError(f'identity changed instance or witnesses at {pair}')
        tiny = None
        if r['id'] in ('AT-rings-sat-dhc', 'AT-rings-sat-dhp', 'AT-rings-3sat-dhc', 'AT-rings-3sat-dhp'):
            a, b = [nodes[i] for i in r['examples']['binary']['path']]
            if a['count'] != '3' or b['count'] != '3':
                raise AssertionError('Expected exactly three solutions')
            out = decode_instance(json.loads(b['instance']))
            cycle = r['id'].endswith('-dhc')
            tiny = check_three(out if cycle else out.graph, cycle)
        if r['id'] in ('AT-assert-sat', 'AT-assert-3sat'):
            circuit, cnf = (decode_instance(json.loads(nodes[i]['instance']))
                            for i in r['examples']['fixture']['path'])
            if ((circuit.ninputs, circuit.gates, circuit.output) != (2, (('or', (0, 1)),), 2)
                    or cnf.nvars != 2 or cnf.clauses != ((1, 2),)):
                raise AssertionError('the asserted OR ports changed')
        candidates = portfolios.get(pair, [])
        if r['steps'] in candidates:
            matched.append('exact-route-portfolio')
        plan = finals.get(r['id'])
        for basis, proof in bases.get(r['id'], ()):
            if (not plan or plan['family'] != basis['family'] or pair != (basis['source'], basis['target'])
                    or proof not in scope):
                raise ValueError(f'wrong computed basis attachment for {pair}')
            matched.append(proof)
        if plan and (r['steps'] != plan['steps'] or r['counting'] != 'bijective' or
                     pair != (plan['source'], plan['target']) or identity or
                     set(scope) != set(matched)):
            raise ValueError(f'wrong final-stage attachment for {pair}')
        indexed.append(dict(r, terminal=plan['family'] if plan else None, scope=scope,
                            compared=matched, attained=attained, identity=identity, tiny=tiny,
                            programs=len(candidates), rawGap=cell.get('raw_exact_gap')))
    raw = {(r['source'],r['target']) for r in indexed if r['counting']=='constant_factor'}
    normalized = {(r['source'],r['target'].removeprefix('normalized-')) for r in indexed
                  if r['target'].startswith('normalized-') and r['counting']=='bijective'}
    if any(pair not in raw or pair not in normalized for pair,c in cells.items() if c.get('raw_exact_gap')):
        raise ValueError('Missing scaled or normalized fallback')
    proofs = dict(records=records, steps=steps, scoped=atlas['scoped_route_optimality_cells'],
                  raw=atlas['raw_exact_resolution'], gapCounts=atlas['classified_raw_gaps'],
                  globalCount=atlas['globally_proven_cells'], width=atlas['witness_width_optimality_cells'])
    proofs['identity'] = {}
    for key in ('identity_optimal', 'three_sat_optimal'):
        name = 'NPFormal.AtlasIdentity.' + key
        proofs['identity'][key] = [name, *anchors[name][:2]]
    def link(key):
        name = 'NPFormal.AtlasScopes.' + key
        return [name, *anchors[name][:2]]

    proofs['terminal'] = {key: dict(label=label, scope=scope, link=link(theorem))
                          for key, (_, label, theorem, scope) in FAMILIES.items()}
    # Each final-stage certificate must attach to its own route ID. Keep
    # supplemental examples separate from the frozen comparison profiles.
    from np.atlas.proof_examples import examples
    proofs['examples'] = examples(indexed)
    proofs['computed'] = sum(bool(bases.get(plan)) for plan in finals)
    proofs['square'] = [link('square_fiber'), link('bank_fiber'), link('contact_bank_minimum')]
    proofs['orGate'] = [link('asserted_or'), link('asserted_or_minimum')]
    return indexed, proofs
