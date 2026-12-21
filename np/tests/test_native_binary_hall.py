"""Direct and difference encodings. Replay every claimed negative answer."""
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile
import unittest

from np.tests.test_native_frontend import encode, verify_drat, verify_lrat, checker, route


def instance(b,k,diff=False,*,n=None,prefix=False,full=False):
    """Forbid points k..2^b-1, optionally merging maximal forbidden subtrees."""
    if n is None:
        n=k+1
    bits=[list(range(i*b+1,i*b+b+1)) for i in range(n)]
    clauses=[]
    def forbid(xs,a):
        return [-x if a>>(b-j-1)&1 else x for j,x in enumerate(xs)]
    for row in bits:
        v=k
        while v<1<<b:
            span=(v&-v) if prefix and v else 1
            clauses.append(forbid(row[:b-span.bit_length()+1],v))
            v+=span
    count=n*b
    for a,c in combinations(bits,2):
        if not diff:
            clauses.extend(forbid(a,v)+forbid(c,v) for v in range(k))
            continue
        aux=[]
        for x,y in zip(a,c,strict=True):
            count+=1
            aux.append(count)
            clauses.extend([[-count,x,y],[-count,-x,-y]])
            if full:
                clauses.extend([[count,-x,y],[count,x,-y]])
        clauses.append(aux)
    return count,clauses


def costs(k):
    return k*k*(k+1)//2, (11*k**3-6*k*k-2*k)//3


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class BinaryHallTests(unittest.TestCase):
    def run_case(self, n, rows, seed=None, lrat=True, flags=()):
        with tempfile.TemporaryDirectory(dir=route.WORK) as d:
            src,proof=Path(d)/"input.cnf",Path(d)/"proof"
            data=encode(n,rows,seed)
            src.write_bytes(data)
            p=subprocess.run([route.FRONT,*(["--lrat"] if lrat else []),*flags,src,proof],
                             timeout=20,capture_output=True)
            self.assertIn(p.returncode,(0,10,20),p.stderr)
            lines=p.stdout.decode().splitlines()
            self.assertEqual(lines.count("c proof-ready"),int(lrat and p.returncode==20))
            fields=next(x for x in lines if x.startswith("c path ")).split()[1:]
            stats=dict(zip(fields[::2],fields[1::2],strict=True))
            if p.returncode==20:
                if lrat:
                    verify_lrat(src,proof,timeout=20)
                else:
                    verify_drat(checker(False),src,proof,timeout=20)
                with proof.open("rb") as f:
                    self.assertEqual(sum(1 for _ in f),int(stats["proof_steps"]))
            elif p.returncode==10:
                route.verify_model(data,lines)
            else:
                self.assertEqual(proof.stat().st_size,0)
            return p.returncode,stats

    def test_signed_shuffles_and_domains(self):
        for diff in (False,True):
            for b,k in ((2,2),(2,3),(2,4),(3,5),(3,8),(5,22),(8,9)):
                for seed in (None,93):
                    with self.subTest(diff=diff,b=b,k=k,seed=seed):
                        n,rows=instance(b,k,diff,prefix=seed is not None)
                        status,s=self.run_case(n,rows,seed)
                        self.assertEqual((status,s["path"]),(20,"binary-hall"))
                        mutex,tail=costs(k)
                        self.assertEqual(int(s["bit_width"]),b)
                        self.assertEqual(int(s["differences"]),int(diff))
                        self.assertEqual(int(s["mutexes"]),mutex)
                        self.assertEqual(int(s["proof_steps"]),int(s["decoder"])+mutex+tail)

    def test_full_witness_and_drat(self):
        for diff in (False,True):
            self.assertEqual(self.run_case(*instance(4,9,diff,full=True),seed=2,lrat=False)[0],20)

    def test_satisfiable_perturbations(self):
        for diff in (False,True):
            for b,k in ((2,3),(3,5)):
                n,rows=instance(b,k,diff)
                # Every clause in the direct or one-way encoding is critical
                # except a direction on a bit which is constant on the domain.
                for i in range(len(rows)):
                    if b>2 and i not in (0,len(rows)-1):
                        continue
                    status,_=self.run_case(n,rows[:i]+rows[i+1:],seed=i)
                    self.assertNotEqual(status,20)
                self.assertNotEqual(self.run_case(*instance(b,k,diff,n=k))[0],20)

    def test_tiny_domains_against_enumeration(self):
        n,rows=instance(2,2)
        for mask in range(1<<6):
            cs=rows[:6]+[c for i,c in enumerate(rows[6:]) if (mask>>i)&1]
            sat=any(all(any(bits[abs(x)-1]==(x>0) for x in c) for c in cs)
                    for bits in product((False,True),repeat=n))
            status,_=self.run_case(n,cs,seed=mask)
            self.assertEqual(status==20,not sat)

    def test_limits_and_flags(self):
        n,cs=instance(3,5)
        self.assertNotEqual(self.run_case(n,cs,flags=["--no-hall"])[1]["path"],"binary-hall")
        n,cs=instance(7,65,True,prefix=True)
        self.assertNotEqual(self.run_case(n,cs)[1]["path"],"binary-hall")

    def test_one_bit_one_slot_and_width_cap(self):
        for b,k in ((1,1),(1,2),(2,1)):
            with self.subTest(b=b,k=k):
                status,s=self.run_case(*instance(b,k))
                self.assertEqual((status,s["path"]),(20,"binary-hall"))
        n,rows=instance(17,2,True,prefix=True)
        self.assertNotEqual(self.run_case(n,rows)[1]["path"],"binary-hall")

    def test_sparse_domain_bounds(self):
        # Non-prefix bans containing just two positions, and arbitrary
        # phases. Use a proper subset of the eight patterns as legal slots.
        for diff in (False,True):
            n,rows=instance(3,8,diff,n=7)
            rows.extend([[-x,-x-2] for x in range(1,22,3)])
            self.assertEqual(self.run_case(n,rows,seed=7)[1]["path"],"binary-hall")

    def test_wrong_sign_in_last_pair(self):
        for diff in (False,True):
            n,rows=instance(3,7,diff)
            bad=rows[-2] if diff else rows[-1]
            bad[-1]*=-1
            status,stats=self.run_case(n,rows,seed=4)
            self.assertNotEqual(status,20)
            self.assertNotEqual(stats["path"],"binary-hall")
