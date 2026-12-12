"""Apply a research variant between two fixed registered bijections."""

from dataclasses import replace

from np.routing import certified_primitive


def surround(before, middle, after):
    """Transport ordinary witnesses, decision maps and optional finite tags.

    The caller builds and checks any size formulas for the new step.
    This leaves the registered path and its primitive formulas intact.
    """
    for r in (before, after):
        if r.counting != 'bijective' or r.encode is None:
            raise ValueError('the surrounding maps must be bijective')
    if middle.encode is None or (middle.encode_tagged is None) != (middle.decode_tagged is None):
        raise ValueError('incomplete witness maps')
    for a, b in ((before, middle), (middle, after)):
        if a.target_id != b.source_id or a.target != b.source:
            raise ValueError('incompatible adjacent relations or instances')

    def encode(w):
        return after.encode(middle.encode(before.encode(w)))

    def decode(y):
        return before.decode(middle.decode(after.decode(y)))

    def encode_tagged(w, tag):
        return after.encode(middle.encode_tagged(before.encode(w), tag))

    def decode_tagged(y):
        w, tag = middle.decode_tagged(after.decode(y))
        return before.decode(w), tag

    return replace(middle, id=f'{before.id}>{middle.id}>{after.id}',
                   source_id=before.source_id, source=before.source,
                   target_id=after.target_id, target=after.target, predicted_size=after.predicted_size,
                   encode=encode, decode=decode, encode_tagged=encode_tagged if middle.encode_tagged else None,
                   decode_tagged=decode_tagged if middle.decode_tagged else None)


def consumers(data, catalogue, replacements, adapters):
    """Find exact ranked paths ending in one of the checked suffixes.

    Each signature gives source, target, constructor and options. Include
    direct steps and permit an empty tail after the replaced primitive.
    """
    entries = {item['id']: item for item in data['implementations']}
    selected = set(data['frontier']['implemented_problem_ids'])

    def matches(key, signature):
        item = entries.get(key)
        return bool(item and certified_primitive(item) and signature == (
            item['source'], item['target'], item['function'], item.get('options', {})))

    starts = {key: sig for key, sig in replacements.items() if matches(key, sig)}
    tails = {key: sig for key, sig in adapters.items() if matches(key, sig)}
    for key, (src, dst, _, _) in starts.items():
        if src in selected and dst in selected:
            yield dict(id=key, source=src, target=dst, prefix=[], suffix=[key])
    for row in catalogue['routes']:
        path = row.get('steps', ())
        if (row['source'] not in selected or row['target'] not in selected or not path
                or row['counting'] != 'bijective' or row.get('status') != 'tested'):
            continue
        i = len(path)-1
        while i >= 0 and path[i] in tails:
            i -= 1
        if i < 0 or path[i] not in starts:
            continue
        node = row['source']
        for key in path:
            step = entries.get(key)
            if not step or not certified_primitive(step) or step['source'] != node:
                break
            node = step['target']
        else:
            if node == row['target']:
                yield dict(id=row['id'], source=row['source'], target=node,
                           prefix=path[:i], suffix=path[i:])
