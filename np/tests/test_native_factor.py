"""Output adapters preserve each signed premise block and all input variables."""
from pathlib import Path
import tempfile
import unittest

from np.native_sat.bench import verify_model
from np.native_sat.rewrite.factor import order_rat, ordered_line, project_model


class FactorAdapters(unittest.TestCase):
    def test_group_order(self):
        for line in (b"7 d 2 3 0\n",b"10 -1 3 0 7 9 0\n",b"14 1 0 -3 6 -4 5 0\n"):
            self.assertEqual(ordered_line(line),line)
        line=b"100 -5 3 0 7 2 -91 18 2 -10 -80 9 10 5 0\n"
        fixed=b"100 -5 3 0 7 2 -10 -80 9 10 5 -91 18 2 0\n"
        self.assertEqual(ordered_line(line),fixed)
        self.assertEqual(ordered_line(fixed),fixed)
        with self.assertRaises(ValueError):
            ordered_line(b"10 2 0 -5 4 -3\n")
        with tempfile.TemporaryDirectory() as tmp:
            src,dst=Path(tmp)/"source",Path(tmp)/"ordered"
            src.write_bytes(line+fixed)
            self.assertEqual(order_rat(src,dst),1)
            self.assertEqual(dst.read_bytes(),fixed+fixed)
            with self.assertRaises(TimeoutError):
                order_rat(src,Path(tmp)/"over",0)

    def test_model_projection_and_rejection(self):
        with tempfile.TemporaryDirectory() as tmp:
            src,answer=Path(tmp)/"input",Path(tmp)/"model"
            src.write_bytes(b"c test\np cnf 2 2\n1 0\n-2 0\n")
            for i,bits in enumerate(("1 3 -2 4 0","-1 -2 3 0","1 4 0","1 -2 4 0 7","1 -2 3","1 -2 2 0")):
                out=Path(tmp)/str(i)
                answer.write_text("s SATISFIABLE\nv "+bits+"\n")
                def check():
                    project_model(src,answer,out)
                    with src.open("rb") as f:
                        verify_model(f,out.read_text().splitlines())
                if i:
                    with self.assertRaises(ValueError):
                        check()
                else:
                    check()
                    self.assertIn("v 1 -2 0",out.read_text())
