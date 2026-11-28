"""Bounded signed-row discovery; this output is not an unrestricted proof."""
import hashlib
from itertools import product
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.optimality.memory import limit_memory,peak_memory


def bits_width(z):
    return max(1,(z if z>=0 else -z-1).bit_length()+1)


def catalogue(n,a_bits,r_bits):
    rows={}
    worlds=[tuple(bool(u>>i&1) for i in range(n)) for u in range(2**n)]
    for coefficients in product(range(-(1<<(a_bits-1)),1<<(a_bits-1)),repeat=n):
        sums=[sum(a for a,b in zip(coefficients,w) if b) for w in worlds]
        for rhs in range(-(1<<(r_bits-1)),1<<(r_bits-1)):
            mask=sum(1<<u for u,value in enumerate(sums) if value<=rhs)
            row=dict(coefficients=list(coefficients),rhs=rhs,
                     nnz=sum(a!=0 for a in coefficients),
                     coefficient_l1=sum(abs(a) for a in coefficients),
                     a_bits=max(map(bits_width,coefficients),default=1),r_bits=bits_width(rhs))
            # For each separately enumerated field cap, fewer nonzeros wins.
            # Smaller actual fields are also searched under their own cap.
            key=lambda r:(r['nnz'],r['a_bits'],r['r_bits'],r['coefficient_l1'],r['coefficients'],r['rhs'])
            if mask not in rows or key(row)<key(rows[mask]):rows[mask]=row
    return list(rows.items())


def check_candidate(h,rows):
    n=h+2;fibers=[[] for _ in range(4)]
    for u in range(2**n):
        w=tuple(bool(u>>i&1) for i in range(n))
        if all(sum(a for a,b in zip(row['coefficients'],w) if b)<=row['rhs'] for row in rows):
            fibers[u>>h].append(u&((1<<h)-1))
    if fibers[0] or fibers[3] or not fibers[1] or not fibers[2]:return None
    q=[len(tags) for tags in fibers]
    return q,fibers


def cost(h,rows):
    n=h+2;m=len(rows);a=max(row['a_bits'] for row in rows);r=max(row['r_bits'] for row in rows)
    return [n,m,sum(row['nnz'] for row in rows),a,r,m*(n*a+r)]


def discover():
    candidates={};profiles=[]
    for h,a_bits,r_bits in product(range(3),(1,2),(1,2)):
        cat=catalogue(h+2,a_bits,r_bits);accepted=0;one_row=0
        for i,(left_mask,left) in enumerate(cat):
            for right_mask,right in cat[i:]:
                mask=left_mask&right_mask
                block=(1<<(1<<h))-1
                if mask&block or mask>>(3*(1<<h)):continue
                first=(mask>>(1<<h))&block;second=(mask>>(2*(1<<h)))&block
                if not first or not second:continue
                rows=[left,right];counts=[0,first.bit_count(),second.bit_count(),0]
                actual=check_candidate(h,rows)
                assert actual is not None and actual[0]==counts
                accepted+=1
                contracts=['decision']
                if counts[1]==counts[2]:
                    contracts.append('exact' if counts[1]==1 else 'strict_uniform')
                vector=cost(h,rows)
                for contract in contracts:
                    key=contract,tuple(vector)
                    if key not in candidates:
                        candidates[key]=dict(contract=contract,cost=vector,helper_bits=h,
                            factor=counts[1] if counts[1]==counts[2] else None,
                            boundary_counts=counts,rows=rows,
                            helper_completions=actual[1])
            if check_candidate(h,[left]) is not None:one_row+=1
        assert one_row==0
        profiles.append(dict(h=h,coefficient_cap=a_bits,rhs_cap=r_bits,
            distinct_threshold_rows=len(cat),tested_pairs=len(cat)*(len(cat)+1)//2,
            decision_pairs=accepted,one_row_encodings=one_row))
    frontier=[]
    for candidate in candidates.values():
        if any(other['contract']==candidate['contract'] and other['cost']!=candidate['cost']
               and all(a<=b for a,b in zip(other['cost'],candidate['cost']))
               for other in candidates.values()):continue
        frontier.append(candidate)
    return profiles,sorted(frontier,key=lambda row:(row['contract'],row['cost']))


def main():
    started=time.monotonic();memory=limit_memory(200)
    profiles,frontier=discover()
    result=dict(successful=True,canonical_admission=False,discovery_only=True,
        scope='Two retained XOR ports, 0..2 private Boolean bits, at most two signed rows, coefficient/RHS fields at most two bits. Every field-cap threshold truth table and unordered pair is searched. For each cap, a minimum-nonzero representative per row truth table suffices for size discovery; this is not an inventory of all syntactic gadgets.',
        cost_coordinates=['variables','rows','nonzeros','coefficient_bits','rhs_bits','dense_payload_bits'],
        profiles=profiles,frontier=frontier,novelty='unestablished; elementary slack-bit reformulation',
        proof_obligations=['All-helper source-polarity and coefficient-field bounds',
            'No-helper RHS width bound and all-helper dense-payload lower bound',
            'RHS-one exact and strict-helper lower bounds and attained ordinary codecs',
            'Canonical Lean proof and native integration before admission'],
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-started)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(frontier=[{k:v for k,v in row.items() if k not in ('rows','helper_completions')} for row in frontier],
        peak_job_commit_bytes=peak_memory(),elapsed_seconds=result['elapsed_seconds']),indent=2))


if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    main()
