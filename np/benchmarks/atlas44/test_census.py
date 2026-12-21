"""Small truth-table controls for the offline C++ diagnostic."""
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from np.tests.test_native_frontend import encode, table
from np.tests.test_native_rewrite import models


def conjunction(y, a, b):
    return [[-y,a],[-y,b],[y,-a,-b]]


@unittest.skipUnless(shutil.which("g++"),"g++ required for circuit diagnostics")
class Census(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.exe = cls.root/"census.exe"
        subprocess.run(["g++","-std=c++17","-Wall","-Wextra","-Wpedantic","-O2",
                        Path(__file__).with_name("census.cpp"),"-o",cls.exe],
                       check=True,timeout=120)

    def circuit(self, n, rows):
        path = self.root/"input.cnf"
        path.write_bytes(encode(n,rows))
        data = subprocess.check_output([self.exe,path,self.root],timeout=10)
        return json.loads(data)

    def test_signed_adders(self):
        r = self.circuit(4,conjunction(-3,1,-2) + table([1,2,4],lambda a:sum(a)%2))
        self.assertEqual((r["xor"],r["and"],r["pairs2"],r["paired2"],r["pairs3"]),(1,1,1,1,0))
        votes = [[s*4,-s*a,-s*b] for a,b in combinations([1,-2,3],2) for s in (1,-1)]
        r = self.circuit(5,votes+table([1,2,3,5],lambda a:sum(a)%2==0))
        self.assertEqual((r["maj"],r["xor"],r["pairs3"],r["paired3"]),(1,1,1,1))
        self.assertEqual(r["sim_models"],512)
        r = self.circuit(5,votes[:-1]+table([1,2,3,5],lambda a:sum(a)%2))
        self.assertEqual((r["maj"],r["pairs3"]),(0,0))

    def test_mux_and_propagation(self):
        mux = [[-1,-2,4],[-1,2,-4],[1,-3,-4],[1,3,4]]
        r = self.circuit(6,[[5,5],[-5,6],[1,-1]]+[row+[-6] for row in mux])
        self.assertEqual((r["fixed"],r["free"],r["mux"],r["sim_models"]),(2,3,1,512))
        self.assertEqual(self.circuit(4,mux[:-1])["mux"],0)

    def test_structural_and_semantic(self):
        # Complementary output signs, plus two parenthesizations of a conjunction.
        rows = (conjunction(4,1,2) + conjunction(-5,2,1) + conjunction(6,4,3)
                + conjunction(7,2,3) + conjunction(-8,1,7))
        r = self.circuit(8,rows)
        self.assertEqual((r["structural"],r["sim_models"]),(1,512))
        for key in ("sim256","sim512"):
            self.assertEqual(r[key]["sizes"],{"2":2})
            self.assertEqual(r[key]["beyond_structure"],1)
        pairs = (self.root/"pairs.txt").read_text().splitlines()
        self.assertEqual(len(pairs),1)
        self.assertEqual(list(map(int,pairs[0].split()))[:3],[0,6,-8])
        lines = (self.root/"0.cnf").read_text().splitlines()
        n = int(lines[0].split()[2])
        probe = [list(map(int,r.split()))[:-1] for r in lines[1:]]
        self.assertFalse(any(models(n,probe)))
        self.assertTrue(any(models(n,probe[2:])))

    def test_feedback_cut(self):
        rows = conjunction(3,4,1) + conjunction(4,3,2)
        r = self.circuit(4,rows)
        self.assertEqual((r["feedback"], r["free"], r["and"]),(1,3,1))
        self.assertTrue(0 < r["sim_models"] < 512)
