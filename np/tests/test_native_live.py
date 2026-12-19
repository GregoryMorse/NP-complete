"""Exercise learnt premises and decision-prefix discharges against original CNFs."""
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest

from np.native_sat import route
from np.tests.test_native_components import choices
from np.tests.test_native_frontend import complete_graph, encode

LIVE = route.WORK / ("atlas-live"+route.EXE)


def examples():
    yield "component", choices([range(3), range(3,6), *([range(6)]*5)])
    yield "clique", choices([range(6)]*7)
    yield "parity", complete_graph(3)


@unittest.skipUnless(LIVE.exists(), "build with python -m np.native_sat.build --live-only")
class LiveTests(unittest.TestCase):
    def checked(self,n,rows,expected,*args):
        data = encode(n,rows)
        with tempfile.TemporaryDirectory(dir=route.WORK) as d:
            src, proof = Path(d)/"input.cnf", Path(d)/"proof.lrat"
            src.write_bytes(data)
            result = subprocess.run([LIVE,"--first=0","--cap-us=200000",*args,src,proof],
                                    capture_output=True,timeout=15)
            self.assertEqual(result.returncode, expected, (result.stderr, rows[:4]))
            lines = result.stdout.decode().splitlines()
            self.trace = lines
            if expected==20:
                route.verify_lrat(src,proof,timeout=15)
            elif expected==10:
                route.verify_model(data,lines)
            else:
                self.assertIn("s UNKNOWN",lines)
            fields = next(line for line in lines if line.startswith("c mode ")).split()[3:]
            return [s for s in lines if s.startswith("c hook ")],dict(zip(fields[::2],map(int,fields[1::2]),strict=True))

    def test_discharge_and_reuse(self):
        for kind,(n,rows) in examples():
            g=n+1
            gated=[list(c)+[-g] for c in rows]
            hooks,st=self.checked(g,gated,10,f"--prefer={g}")
            self.assertIn(f"c hook {kind} conflicts 0 depth 1",hooks[0])
            self.assertEqual(st["hits"],1)
            # Derive -g under the first decision. Reuse it at the root on
            # the other branch. The two sets of extensions must not alias.
            hooks,st=self.checked(g,gated+[list(c)+[g] for c in rows],20,f"--prefer={g}")
            self.assertIn("depth 1",hooks[0])
            self.assertIn("depth 0 units 1",hooks[1])
            self.assertEqual(st["conflicts"],0)

    def test_actual_learned_unit(self):
        for kind,(n,rows) in examples():
            g=n+1
            hidden=[list(c)+[-g] for c in rows]+[[g,g+1],[g,-g-1]]
            hooks,st=self.checked(g+1,hidden,20,"--first=1",f"--prefer={-g}")
            self.assertIn(f"c hook {kind} conflicts 1 depth 0 units 1",hooks[0])
            self.assertEqual(st["conflicts"],1)

    def test_actual_learned_binary(self):
        n,rows=choices([range(6)]*7)
        a,b=rows.pop(7)
        rows.extend([[a,b,n+1],[a,b,-n-1]])
        flags=["--first=1",f"--prefer={-a}",f"--prefer={-b}"]
        hooks,active=self.checked(n+1,rows,20,*flags)
        self.assertIn("clique conflicts 1 depth 0 units 0 binaries 1",hooks[0])
        self.assertEqual(active["hits"],1)
        for ctrl in ("--plain","--observer"):
            hooks,stats=self.checked(n+1,rows,20,*flags,ctrl)
            self.assertFalse(hooks)
            self.assertGreater(stats["conflicts"],1)

    def test_deep_guards(self):
        for kind,(n,rows) in examples():
            bits=[n+1,-n-2,n+3]
            cnf=[list(c)+[v*s for v,s in zip(bits,sign,strict=True)]
                 for sign in product([-1,1],repeat=3) for c in rows]
            hooks,_=self.checked(n+3,cnf,20,*(f"--prefer={v}" for v in bits))
            self.assertIn(f"c hook {kind} conflicts 0 depth 3",hooks[0])

    def test_root_caps_and_abstention(self):
        n,rows=choices([range(6)]*7)
        self.assertIn("depth 0",self.checked(n,rows,20,"--depth=0")[0][0])
        self.checked(n,rows,0,"--first=1000","--stop=1")
        self.checked(0,[],10)
        self.checked(0,[[]],20)
        self.checked(1,[[1,-1],[1,1]],10)
        self.checked(1,[[1],[-1]],20)

    def test_selective_observation_and_no_attachment(self):
        n,rows=choices([range(6)]*7)
        opts=["--screen","--verbose","--depth=8"]
        hooks,_=self.checked(n+3,[*rows,[n+1,n+2],[n+2,n+3]],20,*opts)
        self.assertIn("clique",hooks[0])
        self.assertIn(f"c attach 1 observed {n}", self.trace)
        self.assertTrue(any("derived 0 short 0" in s for s in self.trace))
        # A single choice with a pairwise AMO is not cross-row support.
        self.checked(3,[[1,2,3],[-1,-2],[-1,-3],[-2,-3]],10,*opts)
        self.assertIn("c attach 0 observed 0", self.trace)
        # Repetition of the same ternary does not make an XOR table.
        self.checked(3,[[1,2,3]]*4,10,*opts)
        self.assertIn("c attach 0 observed 0", self.trace)
        self.checked(4,[[1,2,3],[-1,-2,3],[-1,2,-3]],10,*opts)
        self.assertIn("c attach 1 observed 3", self.trace)

    def test_cited_binary_and_sparse_relocation(self):
        n,rows=choices([range(6)]*7)
        a,b=rows.pop(7)
        rows.extend([[a,b,n+1],[a,b,-n-1]])
        # Sparse signed variables near the top of the DIMACS range. The
        # decoder has to unmap both the premise bits and new extensions.
        def image(x):
            return (1 if x>0 else -1)*(100002-abs(x))
        cnf=[[image(x) for x in c] for c in rows]
        hooks,_=self.checked(100001,cnf,20,"--wide","--screen","--verbose","--first=1",
                             f"--prefer={image(-a)}",f"--prefer={image(-b)}")
        self.assertIn("clique",hooks[0])
        cited=[s.split() for s in self.trace if s.startswith("c cited ")]
        self.assertEqual(len(cited),1)
        self.assertEqual(set(map(int,cited[0][8:-1])),{image(a),image(b)})
        self.assertTrue(any("slices 1" in s for s in self.trace))
        self.assertTrue(any("derived 1 short 1" in s for s in self.trace))

    def test_slice_drops_whole_clauses_only(self):
        n,rows=choices([range(6)]*7)
        # A free literal in one mutex restores satisfiability. Filtering
        # just the extra literal would reintroduce a false Hall core.
        cnf=[list(c) for c in rows]
        cnf[7].append(n+1)
        self.checked(100001,cnf,10,"--wide","--verbose")
        self.assertTrue(any("slices 1" in s for s in self.trace))

    def test_small_random_models_and_proofs(self):
        rng=Random(156)
        for _ in range(60):
            n=rng.randrange(2,7)
            rows=[[v*rng.choice([-1,1]) for v in rng.sample(range(1,n+1),rng.randint(2,min(4,n)))]
                  for _ in range(rng.randrange(3,35))]
            sat=any(all(any(bits[abs(l)-1]==(l>0) for l in c) for c in rows)
                    for bits in product([False,True],repeat=n))
            self.checked(n,rows,10 if sat else 20)
