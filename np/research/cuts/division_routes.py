"""Use the guarded Max-Cut prefix with the registered exact ILP suffixes."""

import re

from np.formal.generate_numeric_routes import validate_primitives
from np.reductions import Reduction, count_factor, decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.graph_deletion.typed_routes import TARGETS
from np.routing import approved_fallback, build_path, route_registry

from .division import odd_clique_division
from .routes import IMPORTS as EXACT_IMPORTS, NODES, PRIMITIVE, PROBE_IMPORTS as EXACT_PROBES
from .routes import SOURCE, STEPS, selected, view


NAMESPACE = 'OddCliqueRoutes'
PREFIX = 'odd-clique-division'
IMPORTS = (*EXACT_IMPORTS, 'CutDivision')
PROBE_IMPORTS = (*EXACT_PROBES, 'OddCliqueRouteProbes')


def guarded_routes(data=None, catalogue=None):
    """Derive conditional alternatives from the actual registered exact routes."""
    data = registry() if data is None else data
    catalogue = route_registry() if catalogue is None else catalogue
    validate_primitives(data, STEPS)
    alternatives = []
    for row in selected(catalogue):
        assert row['source'] == SOURCE and row['steps'][0] == PRIMITIVE, row['id']
        assert approved_fallback(row, data), row['id']
        alternatives.append(dict(
            id=f'{PREFIX}-{row["target"]}', source=SOURCE, target=row['target'],
            steps=(PREFIX, *row['steps'][1:]), reference_route=row['id'],
            counting='constant_factor', guard='odd_clique_at_max_minus_one',
        ))
    assert len({r['id'] for r in alternatives}) == len(alternatives)
    return alternatives


def _assemble(record, source):
    prefix = odd_clique_division(source)
    tail = build_path('binary-ilp', record['steps'][1:], prefix.target)
    if tail.counting != 'bijective' or tail.target_id != record['target'] or tail.encode is None:
        raise AssertionError('guarded route requires its reviewed exact suffix')
    if tail.target.size != tail.predicted_size:
        raise AssertionError('guarded route suffix size mismatch')
    factor = count_factor(prefix)

    def tagged_encode(side, tag):
        return tail.encode(encode_with_tag(prefix, side, tag))

    def tagged_decode(word):
        return decode_with_tag(prefix, tail.decode(word))

    def decode(word):
        return tagged_decode(word)[0]

    return Reduction(
        id=record['id'], source_id=record['source'], target_id=record['target'],
        source=source, target=tail.target, counting='constant_factor', predicted_size=tail.predicted_size,
        decode=decode, encode=lambda side: tagged_encode(side, 0),
        encode_tagged=tagged_encode, decode_tagged=tagged_decode,
        metadata=dict(reference_route=record['reference_route'], steps=list(record['steps']),
                      guard=record['guard'], count_factor=factor,
                      factor_trace=[factor, *([1] * (len(record['steps'])-1))],
                      prefix_parameters=prefix.target.parameters),
    )


def build_guarded_route(identifier, source):
    """Run an explicit conditional route on a source admitted by its guard."""
    for record in guarded_routes():
        if record['id'] == identifier:
            return _assemble(record, source)
    raise ValueError(f'unknown guarded Max-Cut route: {identifier}')


def generate(data, catalogue):
    records = guarded_routes(data, catalogue)
    module = [*('import ' + name for name in IMPORTS), 'set_option autoImplicit false',
              'set_option warningAsError true', '', f'namespace NPFormal.{NAMESPACE}',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    ordinary, graphs, names = [], [], []
    for r in records:
        identifier = r['id']
        assert re.fullmatch(r'[A-Za-z0-9_-]+', identifier)
        name = 'r_' + identifier.replace('-', '_')
        tail = '.identity _'
        for step in reversed(r['steps'][1:]):
            tail = f'.cons ({STEPS[step][4]}).toUniform ({tail})'
        target = NODES[r['target']]
        module.extend((
            f'def {name} : Route CutDivision.guardedProblem {target} :=',
            f'  .cons CutDivision.reduction ({tail})',
            f'theorem {name}_factor (p : CutDivision.Guarded) :',
            f'    (factorTrace {name} p).prod=CutDivision.reduction.factor p := by',
            f'  simp [{name},factorTrace,ParsimoniousReduction.toUniform]',
            f'theorem {name}_strict (p : CutDivision.Guarded) : 1<(factorTrace {name} p).prod :=',
            f'  ({name}_factor p).symm ▸ CutDivision.strict p',
            f'def {name}_witnesses (p : CutDivision.Guarded) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} p))',
            '      (Solutions CutDivision.guardedProblem p × Fin (CutDivision.reduction.factor p)) :=',
            f'  (witnessed {name} p).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor p)))',
            '',
        ))
        calls, probe = ((graphs, 'guardedCoverageProbe') if r['target'] in TARGETS else
                        (ordinary, 'OddCliqueRouteProbes.probes'))
        calls.append(f'  {probe} "{identifier}" {name} {name}_witnesses {view(r["target"],False)}')
        names.extend(f'NPFormal.{NAMESPACE}.{name}{suffix}' for suffix in ('','_factor','_strict','_witnesses'))
    module.extend((f'end NPFormal.{NAMESPACE}', ''))
    imports = [f'import {NAMESPACE}', *('import ' + name for name in PROBE_IMPORTS),
               'open NPFormal NPFormal.CSPRouteProbes NPFormal.' + NAMESPACE]
    return '\n'.join(module), ('\n'.join(imports)+'\n', ordinary, graphs), names, records
