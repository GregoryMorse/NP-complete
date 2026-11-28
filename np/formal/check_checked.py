"""Independent complete inventories for checked graph/ILP proof frontends."""
from itertools import combinations, product
import json

from check_polarity import word, truth
from check_subset_ilp import bits
from check_hamiltonian import _positions
from np.classic import BinaryILP, VertexSubset, brute_witnesses, count, subset_to_ilp
from np.encodings.ilp_polarity import complement_variables
from np.graph_certificates import check_independence_certificate, certified_polarity_mask
from np.graphs import Graph


def check_fixtures(output):
    expected = {(n,g,r,u,labels) for n in range(4) for g in range(2**len(_positions(n,False)))
                for r in range(n+1) for labels in product(range(r),repeat=n) for u in range(2**n)}
    seen, or_seen = set(), set()
    accepted_profiles = rejected_profiles = mask_profiles = mask_values = 0
    source_values = exact_values = strict_values = source_models = strict_models = 0
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind']=='certificate':
            n,g,r,u = (row[key] for key in ('n','graph','r','word'))
            if any(type(x) is not int for x in (n,g,r,u)) or any(type(x) is not int for x in row['labels']):
                raise AssertionError('strict integer certificate coordinates required')
            labels = tuple(row['labels']); key = n,g,r,u,labels
            if key not in expected or key in seen:
                raise AssertionError('complete nonduplicate label/witness inventory required')
            seen.add(key)
            edges = tuple(e for j,e in enumerate(_positions(n,False)) if g>>j&1)
            graph = Graph(n,edges,False); w = bits(n,u)
            independent = all(not(w[a] and w[b]) for a,b in edges)
            classes = all(labels[a]!=labels[b] or (a,b) in edges for a,b in combinations(range(n),2))
            accepted = independent and classes and sum(w)==r
            if any(type(row[key]) is not bool for key in ('classes','independent','size_match','accepted')):
                raise AssertionError('Boolean certificate decisions required')
            if (row['classes'],row['independent'],row['size_match'],row['accepted'])!=(classes,independent,sum(w)==r,accepted):
                raise AssertionError('checked certificate semantics differ')
            if check_independence_certificate(graph,w,labels,size=r)!=accepted:
                raise AssertionError('Python certificate checker differs from ordinary graph conditions')
            accepted_profiles += accepted; rejected_profiles += not accepted
            expected_masks = {(domain,k) for domain in ('vertex-cover','independent-set') for k in range(n+1)} if accepted else set()
            mask_seen = set()
            if accepted:
                actual_alpha = max(sum(x) for x in product((False,True),repeat=n)
                                   if all(not(x[a] and x[b]) for a,b in edges))
                if actual_alpha!=r:
                    raise AssertionError('accepted matching certificate did not bound every independent set')
            for value in row['certified_masks']:
                mkey=value['domain'],value['k']
                if mkey not in expected_masks or mkey in mask_seen or type(value['k']) is not int:
                    raise AssertionError('complete certified threshold/domain mask inventory required')
                mask_seen.add(mkey)
                p=VertexSubset(graph,value['k'],value['domain'])
                mask=certified_polarity_mask(p,w,labels)
                if word(value['mask'],n)!=mask:
                    raise AssertionError('constructive certified mask differs')
                target=complement_variables(subset_to_ilp(p,compact=False).target,mask)
                expected_truth=tuple(target.accepts(bits(n,j)) for j in range(2**n))
                if truth(value['truth'],n)!=expected_truth or type(value['rhs_bits']) is not int or value['rhs_bits']!=target.rhs_bits:
                    raise AssertionError('actual certified-mask rows/fields or full target worlds differ')
                feasible=value['k']<=r if value['domain']=='vertex-cover' else n-r<=value['k']
                if edges and target.rhs_bits!=(1 if feasible else 2):
                    raise AssertionError('matching one/two-bit optimum spectrum differs')
                mask_profiles+=1;mask_values+=2**n
            if mask_seen!=expected_masks:
                raise AssertionError('certified mask profiles incomplete')
        elif row['kind']=='or_ilp':
            n=row['n']
            if type(n) is not int or n not in range(10) or n in or_seen:
                raise AssertionError('complete isolated OR arity inventory required')
            or_seen.add(n)
            p=VertexSubset(Graph(n,(),False),1,'independent-set')
            exact=subset_to_ilp(p,compact=False).target
            strict=BinaryILP(n+1,((-1,)*n+(0,),),(-1,),1,1)
            for prefix,target in (('exact',exact),('strict',strict)):
                matrix=row[prefix+'_matrix'];rhs=row[prefix+'_rhs'];fields=row[prefix+'_fields']
                if any(type(x) is not int for r in matrix for x in r) or any(type(x) is not int for x in rhs+fields):
                    raise AssertionError('integer OR matrix and positive minimal fields required')
                if (tuple(map(tuple,matrix)),tuple(rhs),fields)!=(target.matrix,target.rhs,[1,1]):
                    raise AssertionError('ordinary OR exact/strict integer data differs')
                if type(row[prefix+'_payload']) is not int or row[prefix+'_payload']!=target.parameters['integer_payload_bits']:
                    raise AssertionError('attained dense format payload differs')
            expected_exact=tuple(any(bits(n,u)) for u in range(2**n))
            if truth(row['exact_truth'],n)!=expected_exact:
                raise AssertionError('ordinary OR target complete truth differs')
            if [x['u'] for x in row['sources']]!=list(range(2**n)) or [x['u'] for x in row['targets']]!=list(range(2**(n+1))):
                raise AssertionError('complete OR source/strict target inventories required')
            for value in row['sources']:
                w=bits(n,value['u']);accepted=any(w)
                if type(value['accepted']) is not bool or value['accepted']!=accepted:
                    raise AssertionError('OR source truth differs')
                maps=('exact_image','exact_back','strict_false','strict_true')
                if accepted:
                    expected_maps=(w,w,w+(False,),w+(True,))
                    if any(word(value[key],n+(key.startswith('strict_'))) != image for key,image in zip(maps,expected_maps)):
                        raise AssertionError('ordinary exact/strict source codec differs')
                    source_models+=1
                elif any(key in value for key in maps):
                    raise AssertionError('invalid OR source claimed an image')
            accepted_strict=[]
            for value in row['targets']:
                w=bits(n+1,value['u']);accepted=any(w[:-1])
                if type(value['accepted']) is not bool or value['accepted']!=accepted:
                    raise AssertionError('strict target truth differs')
                if accepted:
                    if word(value['decoded'],n)!=w[:-1] or type(value['tag']) is not bool or value['tag']!=w[-1] or word(value['target_back'],n+1)!=w:
                        raise AssertionError('ordinary strict target/tag inverse differs')
                    accepted_strict.append(w);strict_models+=1
                elif any(key in value for key in ('decoded','tag','target_back')):
                    raise AssertionError('invalid strict OR target claimed a counted inverse')
            if set(brute_witnesses(exact))!={bits(n,u) for u,yes in enumerate(expected_exact) if yes} or set(brute_witnesses(strict))!=set(accepted_strict):
                raise AssertionError('independent ordinary OR native oracle differs')
            if (count(exact),count(strict))!=(2**n-1,2*(2**n-1)):
                raise AssertionError('isolated OR count/division law differs')
            source_values+=2**n;exact_values+=2**n;strict_values+=2**(n+1)
        else:
            raise AssertionError('unknown checked proof fixture')
    if seen!=expected or or_seen!=set(range(10)) or not all((accepted_profiles,rejected_profiles,mask_profiles,source_models,strict_models)):
        raise AssertionError('checked graph/ILP fixture inventory incomplete or vacuous')
    return dict(certificate_profiles=len(seen),accepted_certificates=accepted_profiles,rejected_certificates=rejected_profiles,
                certified_masks=mask_profiles,certified_target_valuations=mask_values,or_profiles=len(or_seen),
                or_source_valuations=source_values,or_exact_valuations=exact_values,or_strict_valuations=strict_values,
                or_source_models=source_models,or_strict_models=strict_models)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    good=lambda r:r['kind']=='certificate' and (r['n'],r['graph'],r['r'],r['word'],r['labels'])==(3,3,2,6,[0,0,1])
    bad=lambda r:r['kind']=='certificate' and (r['n'],r['graph'],r['r'],r['word'],r['labels'])==(3,0,1,1,[0,0,0])
    empty=lambda r:r['kind']=='certificate' and r['n']==0
    or2=lambda r:r['kind']=='or_ilp' and r['n']==2
    def source_image(r):
        value=next(x for x in r['sources'] if x['accepted']);value['exact_image'][0]=not value['exact_image'][0]
    def target_tag(r):
        value=next(x for x in r['targets'] if x['accepted']);value['tag']=not value['tag']
    return reject_corruptions(output,check_fixtures,[
        ('forged-clique-classes',good,lambda r:r.update(classes=False)),
        ('forged-independent-witness',good,lambda r:r.update(independent=False)),
        ('wrong-certificate-size',good,lambda r:r.update(size_match=False)),
        ('invalid-certificate-accepted',bad,lambda r:r.update(accepted=True)),
        ('missing-empty-certificate',empty,None),
        ('missing-certified-threshold',good,lambda r:r['certified_masks'].pop()),
        ('wrong-certified-mask',good,lambda r:r['certified_masks'][0]['mask'].__setitem__(0,not r['certified_masks'][0]['mask'][0])),
        ('wrong-certified-world',good,lambda r:r['certified_masks'][0]['truth'].__setitem__(0,not r['certified_masks'][0]['truth'][0])),
        ('missing-OR-arity',or2,None),
        ('wrong-OR-coefficient',or2,lambda r:r['exact_matrix'][0].__setitem__(0,0)),
        ('wrong-OR-field-width',or2,lambda r:r.update(exact_fields=[2,1])),
        ('wrong-strict-free-column',or2,lambda r:r['strict_matrix'][0].__setitem__(-1,-1)),
        ('wrong-OR-source-image',or2,source_image),
        ('wrong-strict-target-tag',or2,target_tag),
        ('missing-strict-target-world',or2,lambda r:r['targets'].pop()),
        ('forged-strict-payload',or2,lambda r:r.update(strict_payload=3)),
    ])
