"""Small independent controls for projection, proof joining and column certificates."""
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from np.benchmarks.atlas33.strict import check as strict
from np.native_sat import route
from np.native_sat.bench import checker, verify_lrat
from np.native_sat.rewrite.build import BINARY
from np.tests.test_native_frontend import encode, table
from .build import build
from .columns import Normalize, prefix, clauses
from .verify import check, overlap


def parity(xs,out):
    return table([*xs,out],lambda a:sum(a)%2)


def adder(xs,s,c):
    return parity(xs,s)+table([*xs,c],lambda a:sum(a[:-1])//2!=a[-1])


def formula(xs,values):
    return all(any(values[abs(x)]==(x>0) for x in r) for r in xs)


def join(folder,src):
    job=folder/"backend"
    job.mkdir()
    with (job/"answer").open("wb") as stream:
        r=subprocess.run([route.BINARIES["cadical"],"-q","--lrat","--no-binary",folder/"rewrite.cnf",job/"proof"],
                         stdout=stream,timeout=10)
    if r.returncode!=20:
        raise ValueError("unexpected status")
    subprocess.run([BINARY,"join",folder],timeout=10,check=True)
    verify_lrat(src,folder/"prefix")


class Controls(unittest.TestCase):
    def test_signed_closure(self):
        self.assertEqual(overlap([(1,-3),(3,-5)],[(1,5),(1,-5)]),1)
        with self.assertRaises(ValueError):
            overlap([(1,-2),(2,1)],[])

    def test_columns(self):
        for k in (2,3):
            for m in (2,3):
                with self.subTest(k=k,m=m),tempfile.TemporaryDirectory() as name:
                    xs=(1,-2,3)[:k]
                    ys=((-6 if k==3 else 6),-4,5)[:m]
                    rows=adder(xs,6,-7)+adder(ys,8,9)
                    folder=Path(name)
                    proof=folder/"prefix"
                    spec=Normalize(9,rows)
                    r=spec.normalize([(6,-7,*xs),(8,9,*ys)])
                    self.assertEqual(r["linked"],{k+m-1:1})
                    self.assertEqual(r["reject"],0)
                    spec.write(proof)
                    self.assertEqual(sum(prefix(rows,9,proof).values()),r["steps"])
                    if checker(True).is_file():
                        spec.challenge(rows,folder)
                    damaged=proof.read_text().splitlines()
                    damaged[0]=damaged[0].split(" 0 ")[0]+" 0 0"
                    proof.write_text("\n".join(damaged)+"\n")
                    with self.assertRaises(ValueError):
                        prefix(rows,9,proof)
                    bad=Normalize(9,rows)
                    self.assertFalse(bad.cell((6,7,*xs)))

    def test_common_reference(self):
        # Two parenthesizations have one low bit and a potentially different
        # order of the carries. Close their actual low-bit miter with LRAT.
        rows=adder((1,2),4,5)+adder((4,3),6,7)+adder((2,3),8,9)+adder((1,8),10,11)
        rows.extend([(6,10),(-6,-10)])
        spec=Normalize(11,rows)
        stats=spec.normalize([(4,5,1,2),(6,7,4,3),(8,9,2,3),(10,11,1,8)])
        self.assertEqual(stats["linked"],{3:2})
        ref=spec.functions[((1,2,3),0)][0]
        links={x:(f,b) for x,y,f,b in spec.eqs if y==ref}
        f,g=links[6]
        h,k=links[10]
        # ref false forces both miter outputs false, and vice versa.
        a=spec.add([ref],[f,h,len(rows)-1])
        spec.add([],[a,g,k,len(rows)])
        with tempfile.TemporaryDirectory() as name:
            folder=Path(name)
            src,proof=folder/"input",folder/"proof"
            src.write_bytes(encode(11,rows))
            spec.write(proof)
            with proof.open("rb") as f:
                self.assertGreater(strict(rows,len(rows),f)["rat"],0)
            if checker(True).is_file():
                verify_lrat(src,proof)


@unittest.skipUnless(shutil.which("g++"),"g++ required")
class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp=tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root=Path(tmp.name)
        cls.exe=cls.root/"sweep.exe"
        build(cls.exe)
        cls.cuts=cls.root/"cuts.exe"
        build(cls.cuts,"cuts")

    def sweep(self,rows,n,mode="full"):
        tmp=tempfile.TemporaryDirectory(dir=self.root)
        self.addCleanup(tmp.cleanup)
        folder=Path(tmp.name)
        src=folder/"in.cnf"
        src.write_bytes(encode(n,rows))
        r=json.loads(subprocess.check_output([self.exe,src,folder,mode],timeout=10))
        self.assertEqual(check(src,dict(n=n,m=len(rows)),folder),r["steps"])
        return r,folder,src

    def test_associativity_and_join(self):
        rows=parity([1,2],4)+parity([4,3],6)+parity([2,3],5)+parity([1,5],-7)
        a,_,_=self.sweep(rows,7,"rup")
        b,folder,src=self.sweep(rows,7)
        self.assertEqual((a["merged"],b["local"]),(0,1))
        mapping=dict(tuple(map(int,l.split())) for l in (folder/"map").read_text().splitlines())
        projected=list(clauses(folder/"rewrite.cnf",dict(n=7,m=b["output"])))
        count=0
        for bits in product((False,True),repeat=7):
            v=[False,*bits]
            if formula(projected,v):
                for i,x in mapping.items():
                    v[i]=v[abs(x)]==(x>0)
                self.assertTrue(formula(rows,v))
                count+=1
            if formula(rows,v):
                self.assertTrue(formula(projected,v))
        self.assertGreater(count,0)
        path=folder/"map"
        path.write_text("")
        with self.assertRaises(ValueError):
            check(src,dict(n=7,m=len(rows)),folder)
        if BINARY.is_file() and route.BINARIES["cadical"].is_file():
            # The mismatch itself is the only source of inconsistency.
            rows.extend([(6,-7),(-6,7)])
            r,folder,src=self.sweep(rows,7)
            self.assertEqual(r["merged"],1)
            join(folder,src)
            with (folder/"prefix").open("rb") as f:
                strict(rows,len(rows),f)

    def test_full_and_half(self):
        for xs in ((1,-2),(1,2,-3)):
            # Use explicit conjunction / majority encodings for the carry.
            from itertools import combinations
            rows=parity(xs,5)
            if len(xs)==2:
                x,y=xs
                rows.extend([(4,-x,-y),(-4,x),(-4,y)])
            else:
                rows.extend((s*4,-s*x,-s*y) for x,y in combinations(xs,2) for s in (-1,1))
            src=self.root/"adder.cnf"
            src.write_bytes(encode(5,rows))
            hits=[list(map(int,l.split())) for l in subprocess.check_output([self.cuts,src]).splitlines()]
            self.assertEqual(len(hits),1)
            self.assertTrue(Normalize(5,rows).cell(hits[0]))
