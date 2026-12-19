"""Production proof format contracts, including isolated published output."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from np.native_sat import proof_io, route
from np.tests.test_native_binary_hall import instance, encode


class AdviceTests(unittest.TestCase):
    def test_only_complete_new_blocks(self):
        with tempfile.TemporaryDirectory() as d, patch.object(proof_io,"BLOCK",16):
            p=Path(d)/"proof"
            self.assertEqual(proof_io.advise(p,0),0)
            p.write_bytes(bytes(35))
            with patch.object(proof_io.os,"posix_fadvise",create=True) as drop, \
                 patch.object(proof_io.os,"fdatasync",create=True) as sync, \
                 patch.object(proof_io.os,"POSIX_FADV_DONTNEED",42,create=True):
                self.assertEqual(proof_io.advise(p,0),32)
                self.assertEqual(proof_io.advise(p,32),32)
                p.write_bytes(bytes(49))
                self.assertEqual(proof_io.advise(p,32),48)
                self.assertEqual([x.args[1:] for x in drop.call_args_list],[(0,32,42),(32,16,42)])
                self.assertEqual(sync.call_count,2)

    def test_old_build(self):
        with patch.object(proof_io,"DECODER",Path("missing-decoder")):
            self.assertEqual(proof_io.policy("cadical","auto"),"text")
        self.assertEqual(proof_io.policy("front","binary-drop"),"text")


@unittest.skipUnless(proof_io.DECODER.exists(),"build native proof tools")
class ProofIOTests(unittest.TestCase):
    def test_truncated_or_overlong_codes_fail(self):
        for data in (b"", b"a\x80", b"d\x01", b"a\xff\xff\xff\xff\xff", b"z"):
            with self.subTest(data=data):
                p=subprocess.run([proof_io.DECODER,"2"],input=data,capture_output=True,timeout=10)
                self.assertNotEqual(p.returncode,0)

    def test_backend_modes_and_corruption(self):
        for engine in ("cadical","kissat","ae"):
            if engine=="ae":
                from np.benchmarks.blind25.build import binary
                if not binary(engine).exists():
                    continue
            elif not route.BINARIES[engine].exists():
                continue
            with self.subTest(engine=engine),tempfile.TemporaryDirectory(dir=route.WORK) as d:
                src=Path(d)/"test.cnf"
                src.write_bytes(encode(*instance(3,5)))
                for mode in ("text","binary","binary-drop"):
                    dest=Path(d)/mode
                    result=route.solve(src,dest,front_ms=0,backend=engine,proof_mode=mode)
                    self.assertEqual(result["status"],"UNSAT")
                    self.assertEqual(result["binary"],mode!="text")
                    if mode!="text":
                        proof=dest/engine/"proof"
                        self.assertIn(proof.read_bytes()[:1],(b"a",b"d"))
                        self.assertFalse(any(proof.parent.glob("*.lrat")))
                        if engine=="cadical":
                            proof.write_bytes(b"a\x80")
                            with self.assertRaises(subprocess.CalledProcessError):
                                proof_io.check(src,proof,True,10)
                self.assertEqual((Path(d)/"binary"/engine/"proof").read_bytes(),
                                 (Path(d)/"binary-drop"/engine/"proof").read_bytes())
