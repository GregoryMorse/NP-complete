"""Independent ordinary-matrix/model checks for Boolean ILP polarity proofs."""
from collections import Counter
from itertools import product
import json

from check_hamiltonian import _positions
from check_subset_ilp import dimensions, emitted_dimensions, graphs, linear_cases, bits
from check_subsets import KINDS, thresholds
from np.classic import (BinaryILP, VertexSubset, brute_witnesses, conflict_pairs,
                       ilp_models, signed_bits, subset_to_ilp)
from np.encodings.ilp_polarity import complement_variables
from np.encodings.subset_masks import independent_hint, acceptable
from np.graphs import Graph
from np.registry import registry
from np.formulas import predict_parameters
from np.verify import audit_witnesses


STYLES = ('payload', 'unit-rhs')
COSTS = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits', 'witness_bits')


def word(value, length):
    if not isinstance(value, list) or len(value) != length or any(type(x) is not bool for x in value):
        raise AssertionError('complete strictly Boolean word required')
    return tuple(value)


def truth(value, n):
    return word(value, 2**n)


def check_dimensions(row, p):
    if any(type(row[key]) is not int or row[key] < 0 for key in
           ('variables', 'rows', 'nonzeros', 'coefficient_bits', 'rhs_bits', 'payload')):
        raise AssertionError('integer size coordinates required')
    if any(type(x) is not int for line in row['matrix'] for x in line) or any(type(x) is not int for x in row['rhs']):
        raise AssertionError('ordinary signed integer matrix required')
    if emitted_dimensions(row) != dimensions(p):
        raise AssertionError('actual complemented matrix, signed fields or dense payload differs')


def instance(n, mask, bound, domain):
    edges = tuple(e for j, e in enumerate(_positions(n, False)) if mask >> j & 1)
    return VertexSubset(Graph(n, edges, False), bound, domain)


def below(a, b):
    return all(a.parameters[key] <= b.parameters[key] for key in COSTS)


def frontier(points):
    points = set(points)
    return {p for p in points if not any(q != p and all(a <= b for a, b in zip(q, p)) for q in points)}


def check_fixtures(output):
    lines = output.splitlines()
    constructions = {(n, m, k, domain, style) for n, m in graphs() for k in thresholds(n)
                     for domain in KINDS for style in STYLES}
    linear = linear_cases()
    switches = {(name, mask) for name, (n, _, _) in linear.items() for mask in range(2**n)}
    frontiers = {(n, mask, k, domain) for n in range(5) for mask in range(2**len(_positions(n, False)))
                 for k in range(-1, n+2) for domain in KINDS}
    expected_inventory = dict(polarity=len(constructions), switch=len(switches), mask_frontier=len(frontiers))
    if Counter(json.loads(line)['kind'] for line in lines) != expected_inventory:
        raise AssertionError('polarity fixture profile inventory incomplete')
    # Freeze the actual registered records for this read-only replay. The
    # general dispatcher reparses the same JSON on every call; these fixtures
    # make thousands of calls to this one constructor family.
    records = registry()['implementations']
    entries = {e['id']: e for e in records}
    if len(entries) != len(records):
        raise AssertionError('registered constructor IDs must be unique')

    def registered(identifier, p):
        entry = entries[identifier]
        if (entry['function'], entry['source'], entry['target'], entry['counting']) != (
                'subset_to_ilp', p.kind, 'binary-ilp', 'bijective'):
            raise AssertionError('registered polarity constructor or count contract differs')
        r = subset_to_ilp(p, **entry.get('options', {}))
        if (r.source_id, r.target_id, r.counting) != (entry['source'], entry['target'], entry['counting']):
            raise AssertionError('constructor disagrees with frozen registered contract')
        if r.target.parameters != predict_parameters(entry, p):
            raise AssertionError('registered source-statistic formula disagrees with emitted instance')
        return r
    seen, switch_seen, frontier_seen = set(), set(), set()
    source_values = target_values = source_models = target_models = 0
    source_images = target_inverses = positives = negatives = 0
    generic_values = generic_models = generic_inverses = 0
    frontier_source_values = frontier_target_values = frontier_mask_profiles = 0
    frontier_models = nonempty_internal = empty_internal = suboptimal = positive_suboptimal = 0
    payload_savings = positive_savings = tradeoffs = checked_improvements = checked_suboptimal = 0
    proposal_checks = 0
    forms = {}
    for line in lines:
        row = json.loads(line)
        if row['kind'] == 'polarity':
            n, mask, k, domain, style = (row[z] for z in ('n', 'mask', 'bound', 'domain', 'encoding'))
            key = n, mask, k, domain, style
            if key not in constructions or key in seen or any(type(z) is not int for z in (n, mask, k)):
                raise AssertionError('unknown or duplicate registered polarity profile')
            seen.add(key)
            p = instance(n, mask, k, domain)
            r = registered(('V03-' if style == 'payload' else 'V03U-')+domain, p)
            q = r.target
            check_dimensions(row, q)
            metadata = r.metadata['subset_ilp']
            prefix = metadata['baseline_prefix']
            if any(type(row[z]) is not int for z in ('prefix','inside','outside')) or type(row['cardinality']) is not bool:
                raise AssertionError('strict source statistics and Boolean cardinality flag required')
            if (row['prefix'], row['mode'], row['cardinality']) != (
                    prefix, metadata['resolution'], metadata['keep_cardinality']):
                raise AssertionError('actual constructor prefix or boundary policy differs')
            edges = conflict_pairs(p)
            hint_first, hint_last = independent_hint(n, edges), independent_hint(n, edges, True)
            if row['ascending_hint'] != list(hint_first) or row['descending_hint'] != list(hint_last):
                raise AssertionError('minimum-degree hint or deterministic tie order differs')
            hint = hint_last if len(hint_last)>len(hint_first) else hint_first
            selected = set(hint[:max(k,0) if domain=='vertex-cover' else max(n-max(k,0),0)])
            proposal = tuple((i in selected) if domain=='vertex-cover' else (i not in selected) for i in range(n))
            eligible = (metadata['resolution']=='rows' and metadata['keep_cardinality'] and bool(edges)
                        and any((a<prefix and b<prefix) if domain=='vertex-cover' else (a>=prefix and b>=prefix) for a,b in edges))
            accepted = acceptable(n,edges,max(k,0),domain=='vertex-cover',proposal)
            actual_mask = tuple(i<prefix for i in range(n)) if metadata['flipped_mask'] is None else metadata['flipped_mask']
            expected_mask = proposal if eligible and accepted else tuple(i<prefix for i in range(n))
            if word(row['proposal'],n)!=proposal or word(row['selected_mask'],n)!=actual_mask or actual_mask!=expected_mask:
                raise AssertionError('checked proposal, selected mask or lazy fallback differs')
            if any(type(row[z]) is not bool for z in ('eligible','proposal_accepted')) or (row['eligible'],row['proposal_accepted'])!=(eligible,accepted):
                raise AssertionError('checked mask eligibility or acceptance differs')
            inside = sum(actual_mask[a] and actual_mask[b] for a, b in edges)
            outside = sum(not actual_mask[a] and not actual_mask[b] for a, b in edges)
            if (row['inside'], row['outside']) != (inside, outside):
                raise AssertionError('selected-mask conflict shape statistics differ')
            originals, targets = set(brute_witnesses(p)), set(brute_witnesses(q))
            if set(ilp_models(q)) != targets:
                raise AssertionError('native ILP solver disagrees with ordinary complemented rows')
            audit_witnesses(r, originals, targets)
            if [v['u'] for v in row['sources']] != list(range(2**n)):
                raise AssertionError('complete source valuation inventory required')
            if [v['u'] for v in row['targets']] != list(range(2**q.nvars)):
                raise AssertionError('complete target valuation inventory required')
            for value in row['sources']:
                w = bits(n, value['u'])
                if word(value['bits'], n) != w or type(value['accepted']) is not bool or value['accepted'] != (w in originals):
                    raise AssertionError('ordinary source subset truth differs')
                if w in originals:
                    if word(value['image'], q.nvars) != r.encode(w) or word(value['source_back'], n) != w:
                        raise AssertionError('registered source encoder or inverse differs')
                    source_images += 1
                elif any(z in value for z in ('image', 'source_back')):
                    raise AssertionError('invalid source was assigned a counted image')
            for value in row['targets']:
                w = bits(q.nvars, value['u'])
                if word(value['bits'], q.nvars) != w or type(value['accepted']) is not bool or value['accepted'] != (w in targets):
                    raise AssertionError('ordinary complemented target truth differs')
                if w in targets:
                    if word(value['decoded'], n) != r.decode(w) or word(value['target_back'], q.nvars) != w:
                        raise AssertionError('registered target decoder or inverse differs')
                    target_inverses += 1
                elif any(z in value for z in ('decoded', 'target_back')):
                    raise AssertionError('invalid target was assigned a counted inverse')
            source_values += 2**n
            target_values += 2**q.nvars
            source_models += len(originals)
            target_models += len(targets)
            positives += bool(originals)
            negatives += not originals
            base = subset_to_ilp(p, encoding='identity').target
            if style == 'payload':
                if q.parameters['integer_payload_bits'] > base.parameters['integer_payload_bits']:
                    raise AssertionError('new default cannot increase reference payload')
                saved = q.parameters['integer_payload_bits'] < base.parameters['integer_payload_bits']
                payload_savings += saved
                positive_savings += saved and bool(originals)
            if q.coefficient_bits > 2 or style == 'unit-rhs' and q.rhs_bits > 2:
                raise AssertionError('proved coefficient/unit-RHS alphabet bound exceeded')
            forms[key] = q
        elif row['kind'] == 'switch':
            key = row['name'], row['mask_code']
            if key not in switches or key in switch_seen or type(row['mask_code']) is not int:
                raise AssertionError('complete generic mask inventory required')
            switch_seen.add(key)
            n, matrix, rhs = linear[key[0]]
            p = BinaryILP(n, matrix, rhs, signed_bits(a for r in matrix for a in r), signed_bits(rhs))
            mask = bits(n, key[1])
            if word(row['mask_bits'], n) != mask or (tuple(map(tuple, row['source_matrix'])), tuple(row['source_rhs'])) != (matrix, rhs):
                raise AssertionError('generic source data or Boolean mask differs')
            q = complement_variables(p, mask)
            check_dimensions(row, q)
            expected_truth = tuple(q.accepts(bits(n, u)) for u in range(2**n))
            if truth(row['truth'], n) != expected_truth or set(ilp_models(q)) != set(brute_witnesses(q)):
                raise AssertionError('complete generic target truth differs')
            if [v['u'] for v in row['maps']] != list(range(2**n)):
                raise AssertionError('complete generic source worlds required')
            for value in row['maps']:
                w = bits(n, value['u'])
                image = tuple(a != b for a, b in zip(w, mask))
                accepted = p.accepts(w)
                if any(type(value[z]) is not bool for z in ('accepted','image_accepted')) or word(value['image'], n) != image or value['accepted'] != accepted or value['image_accepted'] != q.accepts(image):
                    raise AssertionError('generic affine dot product or XOR image differs')
                if accepted:
                    if word(value['typed_image'], n) != image or word(value['source_back'], n) != w:
                        raise AssertionError('generic typed source inverse differs')
                    generic_models += 1
                elif any(z in value for z in ('typed_image', 'source_back')):
                    raise AssertionError('invalid generic source claimed an inverse')
                generic_values += 1
            accepted_codes = [u for u, accepted in enumerate(expected_truth) if accepted]
            if [v['u'] for v in row['target_maps']] != accepted_codes:
                raise AssertionError('complete generic target inverses required')
            for value in row['target_maps']:
                w = bits(n, value['u'])
                decoded = tuple(a != b for a, b in zip(w, mask))
                if word(value['decoded'], n) != decoded or word(value['target_back'], n) != w:
                    raise AssertionError('generic typed target inverse differs')
                generic_inverses += 1
        elif row['kind'] == 'mask_frontier':
            n, mask, k, domain = (row[z] for z in ('n', 'mask', 'bound', 'domain'))
            key = n, mask, k, domain
            if key not in frontiers or key in frontier_seen or any(type(z) is not int for z in (n, mask, k)):
                raise AssertionError('unknown or duplicate mask-frontier profile')
            frontier_seen.add(key)
            p = instance(n, mask, k, domain)
            base = subset_to_ilp(p, compact=False).target
            source_truth = tuple(p.accepts(bits(n, u)) for u in range(2**n))
            if truth(row['source_truth'], n) != source_truth or truth(row['base_truth'], n) != source_truth:
                raise AssertionError('ordinary source and literal row-reference truths differ')
            if [v['code'] for v in row['targets']] != list(range(2**n)):
                raise AssertionError('every variable mask is needed for a frontier proof')
            costs, rhs_widths, targets = [], [], []
            for value in row['targets']:
                q = complement_variables(base, bits(n, value['code']))
                check_dimensions(value, q)
                actual_truth = truth(value['truth'], n)
                expected_truth = tuple(q.accepts(bits(n, u)) for u in range(2**n))
                if actual_truth != expected_truth or set(ilp_models(q)) != set(brute_witnesses(q)):
                    raise AssertionError('frontier ordinary target truth differs')
                if any(actual_truth[u ^ value['code']] != accepted for u, accepted in enumerate(source_truth)):
                    raise AssertionError('frontier masks must preserve every labelled source world')
                if sum(actual_truth) != sum(source_truth):
                    raise AssertionError('frontier masks must preserve exact counts')
                costs.append((q.coefficient_bits, q.rhs_bits))
                rhs_widths.append(q.rhs_bits)
                targets.append(q)
                proposal=bits(n,value['code'])
                accept=acceptable(n,conflict_pairs(p),max(k,0),domain=='vertex-cover',proposal)
                chosen=value['code'] if accept else 2**min(max(k,0),n)-1
                if type(value['checked_accept']) is not bool or value['checked_accept']!=accept or type(value['chosen_code']) is not int or value['chosen_code']!=chosen:
                    raise AssertionError('arbitrary-proposal validator or chosen-mask fallback differs')
                proposal_checks+=1
                frontier_target_values += 2**n
                frontier_models += sum(actual_truth)
                frontier_mask_profiles += 1
            if set(map(tuple, row['field_frontier'])) != frontier(costs) or row['minimum_rhs'] != min(rhs_widths):
                raise AssertionError('claimed complete field frontier or minimum differs')
            selected = registered('V03-'+domain, p).target
            prefix_target=subset_to_ilp(p,mask_strategy='prefix').target
            if row['selected_rhs'] != selected.rhs_bits or row['prefix_rhs']!=prefix_target.rhs_bits:
                raise AssertionError('checked or prefix-reference field width differs')
            if not below(selected,prefix_target):
                raise AssertionError('checked selector must dominate its prefix reference')
            checked_improvements+=selected.parameters['integer_payload_bits']<prefix_target.parameters['integer_payload_bits']
            if 0 < k < n:
                edges = conflict_pairs(p)
                if edges:
                    nonempty_internal += 1
                    graph_witness = any(sum(w) == k and all(
                        not(w[a] and w[b]) if domain == 'vertex-cover' else w[a] or w[b]
                        for a, b in edges) for w in product((False, True), repeat=n))
                    if set(a for a, _ in costs) != {2} or min(rhs_widths) != (1 if graph_witness else 2):
                        raise AssertionError('one-bit graph-feasibility equivalence or forced coefficient width differs')
                    missed = prefix_target.rhs_bits > min(rhs_widths)
                    checked_suboptimal+=selected.rhs_bits>min(rhs_widths)
                    suboptimal += missed
                    positive_suboptimal += missed and any(source_truth)
                    if not graph_witness and not all(below(selected, q) for q in targets):
                        raise AssertionError('no-one-bit case needs matching simultaneous attainment')
                else:
                    empty_internal += 1
                    forms_here = [registered(prefix+domain, p).target for prefix in ('V03-', 'V03U-')]
                    points = {(q.coefficient_bits, q.rhs_bits) for q in forms_here}
                    if points != frontier(costs) or not all(any(below(form, q) for form in forms_here) for q in targets):
                        raise AssertionError('registered conflict-free forms must attain the complete Pareto frontier')
            frontier_source_values += 2**n
        else:
            raise AssertionError('unknown polarity fixture type')
    if seen != constructions or switch_seen != switches or frontier_seen != frontiers:
        raise AssertionError('full polarity key inventory incomplete')
    if generic_models != generic_inverses:
        raise AssertionError('generic source and target inverse inventories differ')
    for key, q in forms.items():
        if key[-1] == 'payload':
            other = forms[(*key[:-1], 'unit-rhs')]
            p = instance(*key[:-1])
            base = subset_to_ilp(p, encoding='identity').target
            if not below(q, base) and not below(other, base):
                raise AssertionError('registered portfolio must preserve all old coordinate scenarios')
            tradeoffs += not below(q, other) and not below(other, q)
    if not all((payload_savings, positive_savings, tradeoffs, suboptimal, positive_suboptimal)):
        raise AssertionError('savings, tradeoffs and positive prefix-failure controls must be nonvacuous')
    return dict(construction_profiles=len(seen), source_valuations=source_values, target_valuations=target_values,
        source_models=source_models, target_models=target_models, source_images=source_images, target_inverses=target_inverses,
        positive_profiles=positives, negative_profiles=negatives, strict_payload_savings=payload_savings,
        positive_payload_savings=positive_savings, incomparable_style_profiles=tradeoffs,
        generic_profiles=len(switch_seen), generic_source_valuations=generic_values, generic_target_valuations=generic_values,
        generic_models=generic_models, generic_target_inverses=generic_inverses,
        frontier_profiles=len(frontier_seen), frontier_masks=frontier_mask_profiles,
        frontier_source_valuations=frontier_source_values, frontier_target_valuations=frontier_target_values,
        frontier_models=frontier_models, nonempty_internal_profiles=nonempty_internal,
        conflict_free_internal_profiles=empty_internal, prefix_suboptimal_profiles=suboptimal,
        positive_prefix_suboptimal_profiles=positive_suboptimal, checked_improvement_profiles=checked_improvements,
        checked_suboptimal_profiles=checked_suboptimal,arbitrary_proposals_checked=proposal_checks)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions

    def construction(n, mask, k, domain, style):
        return lambda r: r['kind'] == 'polarity' and (
            r['n'], r['mask'], r['bound'], r['domain'], r['encoding']) == (n, mask, k, domain, style)

    normal = construction(3, 1, 2, 'vertex-cover', 'payload')
    unit = construction(3, 0, 1, 'vertex-cover', 'unit-rhs')
    empty = construction(0, 0, 0, 'vertex-cover', 'payload')
    false = construction(3, 1, 0, 'vertex-cover', 'payload')
    wide = lambda r: r['kind'] == 'switch' and (r['name'], r['mask_code']) == ('wide', 1)
    free = lambda r: r['kind'] == 'switch' and (r['name'], r['mask_code']) == ('free/2', 1)
    frontier_row = lambda r: r['kind'] == 'mask_frontier' and (
        r['n'], r['mask'], r['bound'], r['domain']) == (3, 1, 2, 'vertex-cover')

    def bad_encode(r):
        value = next(v for v in r['sources'] if v['accepted'])
        value['image'][0] = not value['image'][0]

    def bad_decode(r):
        value = next(v for v in r['targets'] if v['accepted'])
        value['decoded'][0] = not value['decoded'][0]

    def bad_target_inverse(r):
        value = r['target_maps'][0]
        value['decoded'][0] = not value['decoded'][0]

    def bad_frontier_truth(r):
        r['targets'][0]['truth'][0] = not r['targets'][0]['truth'][0]

    baseline = set(output.splitlines())

    def check_mutant(changed):
        lines = changed.splitlines()
        return check_fixtures('\n'.join([x for x in lines if x not in baseline]+[x for x in lines if x in baseline]))

    return reject_corruptions(output, check_mutant, [
        ('wrong-flipped-prefix', normal, lambda r: r.update(prefix=1)),
        ('wrong-complemented-coefficient', normal, lambda r: r['matrix'][0].__setitem__(0, -1)),
        ('wrong-affine-RHS-shift', normal, lambda r: r['rhs'].__setitem__(0, 1)),
        ('wrong-prefix-source-encoder', normal, bad_encode),
        ('wrong-prefix-target-decoder', normal, bad_decode),
        ('wrong-prefix-conflict-statistic', normal, lambda r: r.update(inside=1)),
        ('nonminimal-polarity-coefficient-width', normal, lambda r: r.update(coefficient_bits=3)),
        ('omitted-polarity-source-world', normal, lambda r: r['sources'].pop()),
        ('omitted-polarity-target-world', normal, lambda r: r['targets'].pop()),
        ('omitted-zero-variable-polarity-profile', empty, None),
        ('constant-false-polarity-made-true', false, lambda r: r['rhs'].__setitem__(0, 0)),
        ('nonminimal-unit-RHS-field', unit, lambda r: r.update(rhs_bits=2)),
        ('wide-complement-sign-flipped', wide, lambda r: r['matrix'][0].__setitem__(0, 2**127)),
        ('omitted-generic-switch-mask', wide, None),
        ('generic-typed-target-inverse', free, bad_target_inverse),
        ('omitted-generic-target-inverse', free, lambda r: r['target_maps'].pop()),
        ('generic-free-world-deleted', free, lambda r: r['truth'].__setitem__(0, False)),
        ('omitted-frontier-mask', frontier_row, lambda r: r['targets'].pop()),
        ('omitted-frontier-target-world', frontier_row, lambda r: r['targets'][0]['truth'].pop()),
        ('wrong-frontier-target-truth', frontier_row, bad_frontier_truth),
        ('forged-one-bit-minimum', frontier_row, lambda r: r.update(minimum_rhs=2)),
        ('forged-complete-field-frontier', frontier_row, lambda r: r.update(field_frontier=[[1, 1]])),
        ('prefix-falsely-claimed-optimal', frontier_row, lambda r: r.update(prefix_rhs=1)),
        ('wrong-greedy-tie-order', normal, lambda r: r['ascending_hint'].reverse()),
        ('wrong-greedy-proposal', normal, lambda r: r['proposal'].__setitem__(0,not r['proposal'][0])),
        ('wrong-selected-mask', normal, lambda r: r['selected_mask'].__setitem__(0,not r['selected_mask'][0])),
        ('wrong-selector-eligibility', normal, lambda r: r.update(eligible=False)),
        ('wrong-proposal-acceptance', normal, lambda r: r.update(proposal_accepted=False)),
        ('forged-arbitrary-mask-acceptance', frontier_row, lambda r: r['targets'][0].update(checked_accept=True)),
        ('wrong-arbitrary-mask-fallback', frontier_row, lambda r: r['targets'][0].update(chosen_code=0)),
    ])
