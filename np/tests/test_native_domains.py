"""Signed EO chains, permuted finite fields, IR and mixed-puzzle regression."""
import unittest
from np.tests import test_native_frontend as front
from np.tests import test_native_adaptive as adapt
from np.tests.test_native_rewrite import models
from itertools import product,combinations
from np.tests.test_native_frontend import encode,table
from np.native_sat import route
from np.native_sat.rewrite import run
from np.benchmarks.atlas10.cover import cascade as chain, cost


def fields(p, eqs):
    cells=[[p*i+j+1 for j in range(p)] for i in range(1+max(max(key) for key,a,rhs in eqs))]
    rows=cells+[[-a,-b] for cell in cells for a,b in combinations(cell,2)]
    for key,a,rhs in eqs:
        for t in product(range(p),repeat=len(key)):
            if (sum(x*y for x,y in zip(t,a))-rhs)%p:
                rows.append([-cells[i][j] for i,j in zip(key,t)])
    return p*len(cells),rows

def triangles(p,unsat):
    # Four triples with a common coordinate. The left sides sum to zero.
    keys=[(0,1,2),(0,2,3),(0,3,4),(0,4,1)]
    return fields(p,[(key, (1,1,p-1) if i%2==0 else (p-1,1,p-1), int(i==3 and unsat)) for i,key in enumerate(keys)])


@unittest.skipUnless(route.FRONT.exists(),"build the frontend first")
class FiniteDomain(unittest.TestCase):
    checked=front.FrontTests.checked

    def test_choice_cycle_all_negated_roots_reachable(self):
        # The union of the guarded arcs has a path 1 -> 4 -> -1.
        # In the first formula the two guards cannot hold together.
        rows = [[1], [2,3], [-2,-3], [-1,-2,4], [-4,-3,-1]]
        closed = rows + [[-1,-3,4], [-4,-2,-1]]
        self.assertEqual(len(list(models(4,rows))),2)
        self.assertFalse(list(models(4,closed)))
        args = ("--no-hall","--no-graph")
        self.checked(encode(4,rows),0,args=args)
        for lrat in (True,False):
            stats = self.checked(encode(4,closed),20,lrat=lrat,args=args)
            self.assertEqual(stats["path"],"cover")

    def test_signed_chains(self):
        for k,d in [(3,1),(3,2),(4,3),(5,2)]:
            n,rows=chain(k,d)
            for seed in (None,17):
                with self.subTest(k=k,d=d,seed=seed):
                    st=self.checked(encode(n,rows,seed),20)
                    self.assertEqual(st["path"],"cover")
                    self.assertEqual(int(st["layers"]),3*d)
                    self.assertEqual(int(st["proof_steps"]),cost(k,d))
        n,rows=chain(3,2)
        self.checked(encode(n,rows,9),20,lrat=False)
        self.checked(encode(n,rows[1:]),0)
        self.checked(encode(n,rows[:-1]),0)
        self.checked(encode(n,rows),0,args=("--no-tables",))

    def test_shuffled_prime_cycle(self):
        for p in (2,3,5,7,11):
            for bad in (False,True):
                n,rows=triangles(p,bad)
                for seed in (12,93):
                    with self.subTest(p=p,bad=bad,seed=seed):
                        st=self.checked(encode(n,rows,seed),20 if bad else 10)
                        self.assertEqual(int(st["field"]),p)
                        self.assertEqual(int(st["projected"]),4)
                        if not bad:
                            self.assertEqual(int(st["rank"]),3)
        self.checked(encode(*triangles(5,True)),20,lrat=False)

    def test_small_model_counts(self):
        for p in (2,3):
            for bad in (False,True):
                n,rows=triangles(p,bad)
                count=sum(1 for _ in models(n,rows))
                self.assertEqual(count,0 if bad else p*p)
                data=encode(n,rows,31)
                signed=[tuple(map(int,r.split()[:-1])) for r in data.splitlines()[1:]]
                self.assertEqual(sum(1 for _ in models(n,signed)),count)

    def test_digit_recovery(self):
        for p in (5,7,11):
            eq=[((0,1,2,3),(2,3,1,4),p-1)]
            n,rows=fields(p,eq)
            for seed in range(3):
                st=self.checked(encode(n,rows,seed),10)
                self.assertEqual((int(st["field"]),int(st["rank"])),(p,1))
            self.checked(encode(n,rows[:-1]),0)
        n,rows=fields(5,[((0,1,2),(1,3,1),b) for b in (1,2)])
        self.checked(encode(n,rows,21),20)

    def test_mixed_boundaries(self):
        # Exhaust the two parity constants and all three pins. There
        # are 32 Boolean assignments to check for each of the 32 cases.
        hits=set()
        for seed,(a,b,x,y,z) in enumerate(product(range(2),repeat=5)):
            rows=table([1,2,3],lambda v:sum(v)%2!=a)+table([2,4,5],lambda v:sum(v)%2!=b)
            rows.extend([[1,3,4],[-1,-3],[-1,-4],[-3,-4]])
            rows.extend([[v if bit else -v] for v,bit in zip((1,2,5),(x,y,z))])
            count=sum(1 for _ in models(5,rows))
            hits.add(count)
            # There is no UNSAT exit from the mixed model finder.
            self.checked(encode(5,rows,seed),10 if count else 0,args=("--no-graph","--no-hall"))
        self.assertEqual(hits,{0,1})

    def test_mixed(self):
        rows=table([1,2,3],lambda v:sum(v)%2)+table([2,4,5],lambda v:sum(v)%2)
        rows.extend([[1,4],[2,5],[1,5,3]])
        st=self.checked(encode(5,rows),10)
        self.assertEqual(st["path"],"mixed")
        self.assertGreater(int(st["nodes"]),1)
        for seed in range(9):
            self.checked(encode(5,rows,seed),10)
        self.checked(encode(5,rows+[[1],[-1]]),0)
        self.checked(encode(5,rows),0,args=("--no-tables",))


@unittest.skipUnless(run.BINARY.is_file(),"build the rewrite tool first")
class Refinement(unittest.TestCase):
    setUp=adapt.Adaptive.setUp
    target=adapt.Adaptive.target
    compile=adapt.Adaptive.compile

    def test_cycle_components(self):
        rows=[[-i-x-1,i+1+(x+1)%3] for i in range(0,9,3) for x in range(3)]
        for seed in (None,0,1,2):
            d,_,mapping,live=self.compile(9,rows,seed=seed)
            self.assertEqual((d["k"],d["r"],d["slice"]),(3,3,0))
            self.assertGreater(d["ir_nodes"],0)
            remap={v:k for k,v in mapping.items()}
            for c in live:
                for l in c:
                    remap.setdefault(abs(l),len(remap)+1)
            self.assertLessEqual(len(remap),13)
            source=[tuple(map(int,r.split()[:-1])) for r in self.src.read_bytes().splitlines()[1:]]
            before=set(models(9,source))
            cnf=[[remap[abs(l)]*(1 if l>0 else -1) for l in c] for c in live]
            after={v[:9] for v in models(len(remap),cnf)}
            self.assertTrue(after<before)
            self.assertEqual((len(before),len(after)),(8,4))
        self.compile(9,rows+[[1]],skip=True)
        if route.BINARIES["cadical"].exists():
            for bad in (False,True):
                self.src.write_bytes(encode(10,rows+([[10],[-10]] if bad else [])))
                row=run.solve(self.src,self.target(),"adaptive","cadical-factor",screen_ms=1000)
                self.assertEqual((row["stage"],row["backend"]),("applied","cadical"))
                self.assertEqual(row["certificate"],"LRAT" if bad else "model")

    def test_density_screen(self):
        self.src.write_bytes(b"p cnf 2000 200000\n"+b"-1 -2 0\n"*512)
        self.assertEqual(run.screen(self.src),(4.0,True))
        self.src.write_bytes(b"p cnf 2000 200000\n"+b"1 2 3 0\n"*512)
        self.assertEqual(run.screen(self.src),(0.15,False))
