"""Count-sensitive ternary terminals for signed NAE with one global phase."""

from dataclasses import replace

from np.families.boolean import TripleFormula
from np.model import CNF
from np.research import bijective_context
from np.research.nae_reverse.compact import compact_sat_to_nae, tag_raw_nae
from np.routing import build_path, certified_primitive, certified_recoverable

CONTRACTS = ('decision', 'exact', 'strict_division')
RAW = 'nae-3sat'
PINNED = 'normalized-nae-3sat'


def raw_consumers(data, catalogue):
    entries = {item['id']: item for item in data['implementations']}
    chosen = set(data['frontier']['implemented_problem_ids'])
    terminal = {}
    for source in ('sat', '3sat'):
        key = f'B03-{source}-nae-3sat'
        item = entries.get(key)
        if (source in chosen and RAW in chosen and item and certified_recoverable(item)
                and item['counting'] == 'constant_factor' and item.get('count_factor') == 2
                and (item['source'], item['target'], item['function'], item.get('options')) ==
                (source, RAW, 'sat_to_nae', dict(source_id=source, normalized=False))):
            terminal[key] = source
            yield dict(id=key, source=source, target=RAW, prefix=[], suffix=[key])
    for row in catalogue['routes']:
        path = row['steps']
        if (row['source'] not in chosen or row['target'] != RAW or not path or path[-1] not in terminal
                or row['counting'] != 'constant_factor' or row.get('count_factor') != 2
                or row.get('status') != 'tested'):
            continue
        node = row['source']
        for key in path[:-1]:
            step = entries.get(key)
            if not step or not certified_primitive(step) or step['source'] != node:
                break
            node = step['target']
        else:
            if node == terminal[path[-1]]:
                yield dict(id=row['id'], source=row['source'], target=RAW,
                           prefix=path[:-1], suffix=[path[-1]])


def dimensions(p, fixed):
    if () in p.clauses:
        return 1, 1
    slots = sum(max(0, len(c)-2) for c in p.clauses)
    return p.nvars+1+slots, len(p.clauses)+(3 if fixed else 1)*slots


def _split(p, compact):
    """Retain the first row of each OR gate and its clause's terminal row."""
    if () in p.clauses:
        return compact
    tape = iter(compact.clauses)
    rows = []
    for c in p.clauses:
        for _ in range(len(c)-2):
            rows.append(next(tape))
            next(tape)
            next(tape)
        rows.append(next(tape))
    if next(tape, None) is not None:
        raise AssertionError('unconsumed NAE rows')
    return TripleFormula(compact.nvars, tuple(rows), RAW)


def build(p, *, source_id='sat', contract='exact'):
    if (not isinstance(p, CNF) or source_id not in ('sat', '3sat')
            or source_id == '3sat' and not p.is_3cnf or contract not in CONTRACTS):
        raise ValueError('bad CNF, source relation or counting contract')
    r = compact_sat_to_nae(p, source_id=source_id, normalized=contract == 'exact')
    if contract == 'decision':
        q = _split(p, r.target)

        def project(w):
            if not q.accepts(w):
                raise ValueError('invalid NAE assignment')
            return tuple(w[i+1] != w[0] for i in range(p.nvars))

        r = replace(r, target=q, predicted_size=q.size, counting='decision_only', metadata={},
                    decode=project)
    elif contract == 'strict_division':
        r = tag_raw_nae(r)
    if dimensions(p, contract != 'decision') != (r.target.nvars, len(r.target.clauses)):
        raise AssertionError('NAE dimension mismatch')
    return replace(r, id='signed-nae-fibers')


def through_prefix(prefix, *, contract='exact'):
    r = build(prefix.target, source_id=prefix.target_id, contract=contract)
    return bijective_context.surround(prefix, r, build_path(r.target_id, (), r.target))
