"""Replay canonical numeric witness maps with independent complete-world oracles."""
import copy
from contextlib import closing
import hashlib
import json
from pathlib import Path
import re

from np.families.numeric import Partition, SubsetSum
from np.formal.check_numeric_ilp import strict_equal
from np.formal.fixture_stream import rows as stream_rows
from np.formal.partition_fixture_check import check_ordinary, check_sum_map
from np.testing import partition_forward as oracle
from np.testing.zero_blocks import encode_three, decode_three, encode_one_hot, decode_one_hot


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_promotion(root, audited):
    manifest=json.loads((root/'numeric_promotion.json').read_text(encoding='utf-8'))
    names={Path(row['destination']).stem for row in manifest['modules']}
    declarations=[]
    for row in manifest['modules']:
        source=root.parent/row['source'];destination=root/row['destination']
        assert digest(source)==row['source_sha256']
        assert digest(destination)==row['destination_sha256']
        transformed=re.sub(r'^import (\w+)$',
            lambda m:'import NPFormal.Numeric.'+m[1] if m[1] in names else m[0],
            source.read_text(encoding='utf-8'),flags=re.M)
        assert destination.read_text(encoding='utf-8')==transformed
        declarations.extend(row['declarations'])
    assert len(declarations)==manifest['functional_declarations']==392
    declarations.extend(manifest['additional_inductive_declarations'])
    assert len(declarations)==len(set(declarations))==396
    assert set(declarations)<=set(audited)
    return dict(modules=len(names),functional_declarations=392,inductive_declarations=4,
        import_only_translation_checked=True)


def check_fixed(row):
    p=SubsetSum((0,0,0),0,1,1)
    one_hot=row['route']=='one_hot_sum'
    strict_equal(row['case'],dict(id='free-three-one-hot' if one_hot else 'free-three',
        items=[0,0,0],bits=1,target=0,target_bits=1,label='three-indexed-free-bits'))
    if row['route']=='free_three_partition':
        q=Partition((1,1,2,2,2,2,4),3)
        return check_ordinary(row,p,q,lambda w:(False,True)+encode_three(w),
            lambda w:decode_three(w[2:]))[0]
    assert set(row)=={'case','valid_input','route','parameters','source_count','target_count',
        'forward','sources','targets'} and row['valid_input'] is True
    if one_hot:
        q=SubsetSum((1,)*8,1,1,1);encode,decode=encode_one_hot,decode_one_hot
    else:
        assert row['route']=='free_three_sum'
        q=SubsetSum((1,1,1,1,2),3,2,2);encode,decode=encode_three,decode_three
    strict_equal(row['parameters'],dict(n=len(q.items),items=list(q.items),target=q.target,
        item_bits=q.item_bits,target_bits=q.target_bits,payload=q.parameters['integer_payload_bits']))
    return check_sum_map(row,p,q,encode,decode)


def fixed_guards(records):
    rejected=[]
    for row in records:
        for name,edit in [('count',lambda r:r.__setitem__('target_count',9)),
            ('payload',lambda r:r['parameters'].__setitem__('payload',0)),
            ('source-inverse',lambda r:r['sources'][0]['source_back'].__setitem__(0,True)),
            ('integer-bit',lambda r:r['sources'][0]['image'].__setitem__(0,0)),
            ('missing-world',lambda r:r['targets'].pop())]:
            bad=copy.deepcopy(row);edit(bad)
            try:check_fixed(bad)
            except (AssertionError,ValueError,KeyError,IndexError,TypeError):
                rejected.append(row['route']+'/'+name)
            else:raise AssertionError('accepted corrupted fixed codec: '+name)
    return rejected


def check_fixtures(*,lean,env,root):
    library=root.parent/'fixtures/numeric/partition_forward.json'
    strict_equal(json.loads(library.read_text(encoding='utf-8')),
        dict(schema_version=1,cases=list(oracle.INVENTORY.values())))
    schedule=oracle.batches();stats={};keys=[];selected={};production=None
    commands=[(f'canonical partition {start}:{start+amount} ({worlds} target worlds)',
        [lean,'-j','1','--run',str(root/'PartitionZeroFixtures.lean'),str(library),str(start),str(amount)])
        for start,amount,worlds in schedule]
    with closing(stream_rows(commands,env=env,cwd=root,timeout=600)) as records:
        for row in records:
            for k,v in oracle.check_record(row).items():stats[k]=stats.get(k,0)+v
            keys.append((row['case']['id'],row.get('route','invalid')))
            key=(row['case']['label'],row.get('route'),row['valid_input'],bool(row.get('source_count')),
                0 in row['case']['items'],bool(row['case']['items']),any(row['case']['items']))
            selected.setdefault(key,row)
            if (row.get('route')=='production_portfolio'
                    and row['case']['items']==[0,0,0] and row['case']['target']==0):
                production=row
    oracle.check_keys(keys)
    for key,value in dict(valid_profiles=4081,invalid_profiles=15,source_worlds=57772,
        target_worlds=529194,source_inverses=10620,target_inverses=10620,
        production_portfolio_profiles=823,production_free_three=2,
        production_strict_base_savings=2,production_strict_legacy_savings=627).items():
        assert stats[key]==value,(key,stats[key],value)
    for field in ('has_zero_profiles','all_zero_profiles','empty_profiles','zero_single_profiles',
        'zero_parity2_profiles','strict_positive_controls','positive_legacy_payload_savings',
        'positive_profiles','zero_profiles','wide_profiles'):
        assert stats[field]>0,field
    rejected=oracle.reject_corruptions(list(selected.values()),keys)
    assert production is not None,'missing production free-three control'
    for name,edit in [
        ('production-wrong-branch',lambda r:r.__setitem__('route','zero_portfolio')),
        ('production-valid-image-wrong-source',lambda r:r['sources'][0].__setitem__('image',r['sources'][1]['image'])),
        ('production-missing-source',lambda r:r['sources'].pop()),
        ('production-old-count-same-model-total',lambda r:r['parameters'].__setitem__('n',8))]:
        bad=copy.deepcopy(production);edit(bad)
        try:oracle.check_record(bad)
        except (AssertionError,ValueError,KeyError,IndexError,TypeError):rejected.append(name)
        else:raise AssertionError('accepted corrupted production codec: '+name)
    commands=[('canonical '+name,[lean,'-j','1','--run',str(root/('Partition'+name+'.lean'))])
        for name in ('FreeThreeFixtures','OneHotFixtures')]
    with closing(stream_rows(commands,env=env,cwd=root,timeout=180)) as stream:
        fixed=list(stream)
    assert [r['route'] for r in fixed]==['free_three_sum','free_three_partition','one_hot_sum']
    fixed_stats={}
    for row in fixed:
        for k,v in check_fixed(row).items():fixed_stats[k]=fixed_stats.get(k,0)+v
    assert fixed_stats['source_worlds']==24 and fixed_stats['target_worlds']==416
    rejected+=fixed_guards(fixed)
    assert len(rejected)==46 and len(set(rejected))==46
    return dict(source_profiles=len(oracle.INVENTORY),portfolio=stats,fixed=fixed_stats,
        rejected_corruptions=rejected,batches=len(schedule),
        source_worlds=stats['source_worlds']+fixed_stats['source_worlds'],
        target_worlds=stats['target_worlds']+fixed_stats['target_worlds'],
        scope='Canonical typed forward portfolios and the actual registered Python emitter, complete zero/source choices and ordinary target inverse maps, raw orientation factors, actual fields and fixed attaining gadgets. Production outputs and both maps are checked against the typed policy and an independent oracle on every accepted source fixture. Scoped frontier bounds do not imply unrestricted k=50 optimality.')
