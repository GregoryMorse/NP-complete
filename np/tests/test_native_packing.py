"""Independent action and ordered packing controls."""
from pathlib import Path
import tempfile
from unittest.mock import patch
import unittest

from np.benchmarks.atlas25.controls import instance,possible
from np.benchmarks.atlas25.strict import check
from np.native_sat import route
from np.tests import test_native_frontend as base
from np.tests.test_native_planning import shuffle,transport


@unittest.skipUnless(route.FRONT.exists(),"build atlas-front")
class OrderedTests(unittest.TestCase):
    checked=base.FrontTests.checked

    def test_changeovers(self):
        for m in (5,6):
            for mask in range(1<<m):
                with self.subTest(m=m,mask=mask):
                    data=base.encode(4*m,instance(m,mask,mask+1))
                    stats=self.checked(data,10 if possible(m,mask) else 20)
                    self.assertEqual(stats["path"],"packing")
                    self.assertEqual(int(stats["groups"]),2)

    def test_near_misses(self):
        data=base.encode(24,instance(6,0))
        self.checked(data,0,args=("--no-packing",))
        rows=instance(6,0)
        wide=[c for c in rows if len(c)==6]
        # Removing just one same-time exclusion forfeits recognition.
        rows.remove([-wide[0][0],-wide[1][0]] if [-wide[0][0],-wide[1][0]] in rows
                    else [-wide[1][0],-wide[0][0]])
        self.checked(base.encode(24,rows),0)
        self.checked(base.encode(28,instance(7,0)),0)
        self.checked(base.encode(24,instance(6,63)),20,lrat=False)

    def test_controller(self):
        with tempfile.TemporaryDirectory(dir=base.WORK) as d:
            src=Path(d)/"input.cnf"
            src.write_bytes(shuffle(*transport(8),seed=44))
            report=route.solve(src,Path(d)/"answer",backend="none",front_ms=2000)
            self.assertEqual(report["status"],"SAT")
            self.assertTrue((Path(d)/"answer/front/answer").read_bytes().startswith(b"c transport-ready"))
            self.assertNotIn("planning_extension",report["stages"][0]["stats"])

    def test_watchdog(self):
        # Exercise budgets without timing assumptions. Simulate a process
        # active at the discovery deadline then finishing on either side
        # of the total cutoff.
        for marker,late in [(True,False),(False,False),(True,True)]:
            with tempfile.TemporaryDirectory() as d:
                dest=Path(d)
                class Watch:
                    def __init__(self,interval,callback):
                        self.callback=callback
                    def start(self):
                        self.callback()
                    def cancel(self):
                        pass
                    def join(self):
                        pass
                with patch.object(route,"Timer",Watch),patch.object(route,"Event") as event, \
                     patch.object(route,"perf_counter",return_value=5 if late else 2), \
                     patch.object(route.subprocess,"Popen") as process:
                    child=process.return_value.__enter__.return_value
                    child.wait.return_value=0
                    def write(*args,stdout,**kw):
                        if marker:
                            stdout.write(b"c transport-ready\n")
                        stdout.write(b"s UNKNOWN\n")
                        stdout.flush()
                        return process.return_value
                    process.side_effect=write
                    event.return_value.wait.return_value=not late
                    status,_,stats=route.attempt("front","input",dest,1,0,completion_deadline=4)
                    self.assertEqual(status,"UNKNOWN" if marker and not late else "TIMEOUT")
                    self.assertEqual(bool(stats.get("planning_extension")),marker)
                    self.assertEqual(child.kill.called,not marker or late)


class StrictTests(unittest.TestCase):
    def test_empty_hints_and_rat_coverage(self):
        db=[[1],[-1]]
        proof=[b"3 2 -1 0 0",b"4 -2 1 0 -3 0",b"5 0 1 2 0"]
        self.assertEqual(check(db,proof),dict(rup=1,pure=1,rat=1))
        for bad in ([*proof[:2],b"5 0 0"],[proof[0],b"4 -2 1 0 0",proof[2]]):
            with self.assertRaises(ValueError):
                check(db,bad)
