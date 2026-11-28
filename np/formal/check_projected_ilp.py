"""Independent ordinary counts and tagged codecs for the two-row lower-bound client."""
from collections import Counter
import copy
from itertools import product
import json

from np.classic import BinaryILP
from check_numeric_ilp import strict_equal, word


def check_record(row):
    if type(row['h']) is not int or not 0 <= row['h'] <= 4:
        raise AssertionError('Unknown complete helper scope')
    h = row['h']
    parameters = dict(h=h, factor=2**h, n=h+2, matrix=[[0]*h+[1,1], [0]*h+[-1,-1]],
                      rhs=[1,-1], coefficient_bits=2, rhs_bits=2, nonzeros=4,
                      payload_bits=4*h+12, fiber_counts=[0,2**h,2**h,0])
    strict_equal({k: row[k] for k in parameters}, parameters)
    if set(row) != set(parameters) | {'forward', 'sources', 'targets'}:
        raise AssertionError('Unexpected projected record fields')
    p = BinaryILP(h+2, parameters['matrix'], parameters['rhs'], 2, 2)
    expected_forward = [dict(ports=[x,y], accepted=x != y) for x,y in product((False,True), repeat=2)]
    strict_equal(row['forward'], expected_forward)
    sources, fibers = set(), Counter()
    for item in row['sources']:
        source = item['source']
        if set(source) != {'ports','tags'} or set(item) != {'source','image','source_back'}:
            raise AssertionError('Malformed tagged source')
        ports, tags = word(source['ports'],2), word(source['tags'],h)
        key = ports,tags
        if ports[0] == ports[1] or key in sources:
            raise AssertionError('Invalid or repeated source')
        strict_equal(item['source_back'], source)
        image = word(item['image'],h+2)
        if image != tags+ports or not p.accepts(image):
            raise AssertionError('Ordinary source encoding differs')
        sources.add(key)
        fibers[ports] += 1
    expected_sources = {(ports,tags) for ports in ((False,True),(True,False))
                        for tags in product((False,True),repeat=h)}
    if sources != expected_sources or set(fibers.values()) != {2**h}:
        raise AssertionError('Exact/uniform source fibers differ')
    if len(row['targets']) != 2**(h+2):
        raise AssertionError('Complete target truth table required')
    target_models = set()
    for u,item in enumerate(row['targets']):
        bits = tuple(bool(u>>i&1) for i in range(h+2))
        accepted = p.accepts(bits)
        expected = dict(u=u, accepted=accepted)
        if accepted:
            expected.update(decoded=dict(ports=list(bits[h:]),tags=list(bits[:h])),target_back=list(bits))
            target_models.add(bits)
        strict_equal(item, expected)
    if target_models != {tags+ports for ports,tags in sources}:
        raise AssertionError('Ordinary target models differ')
    return dict(profiles=1, boundary_worlds=4, target_valuations=2**(h+2),
                source_inverses=len(sources), target_inverses=len(target_models),
                exact_profiles=int(h==0), strict_profiles=int(h>0),
                strict_total_models=len(sources) if h>0 else 0)


def check_fixtures(output):
    stats, seen = {},set()
    for line in output.splitlines():
        if not line.strip():continue
        row=json.loads(line)
        if row['h'] in seen:raise AssertionError('Repeated helper profile')
        seen.add(row['h'])
        for key,value in check_record(row).items():stats[key]=stats.get(key,0)+value
    if seen != set(range(5)):raise AssertionError('Missing projected helper profile')
    return stats


def reject_corruptions(examples):
    base=next(r for r in examples if r['h']==1)
    changes={
        'wrong-factor':lambda r:r.__setitem__('factor',1),
        'wrong-fiber-count':lambda r:r['fiber_counts'].__setitem__(1,1),
        'missing-strict-tag':lambda r:r['sources'][0]['source']['tags'].clear(),
        'flipped-port':lambda r:r['sources'][0]['source']['ports'].__setitem__(0,r['sources'][0]['source']['ports'][1]),
        'wrong-encoded-tag':lambda r:r['sources'][0]['image'].__setitem__(0,not r['sources'][0]['image'][0]),
        'wrong-source-inverse':lambda r:r['sources'][0]['source_back']['tags'].__setitem__(0,not r['sources'][0]['source_back']['tags'][0]),
        'missing-model':lambda r:r['sources'].pop(),
        'duplicate-model':lambda r:r['sources'].append(copy.deepcopy(r['sources'][0])),
        'extra-target-model':lambda r:r['targets'][0].__setitem__('accepted',True),
        'wrong-row':lambda r:r['matrix'][0].__setitem__(0,1),
        'wrong-payload':lambda r:r.__setitem__('payload_bits',0),
        'integer-as-boolean':lambda r:r['sources'][0]['image'].__setitem__(0,0),
    }
    for name,mutate in changes.items():
        row=copy.deepcopy(base);mutate(row)
        try:check_record(row)
        except (AssertionError,KeyError,TypeError,ValueError,IndexError):continue
        raise AssertionError('Accepted corruption: '+name)
    return list(changes)
