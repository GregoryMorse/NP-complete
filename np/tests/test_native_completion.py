"""Deadline accounting without wall-clock races."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from np.native_sat import route


class CompletionTests(unittest.TestCase):
    def attempt(self, prefix, *, engine="front", late=False, extra=b"", proof=4):
        with TemporaryDirectory() as d:
            folder = Path(d)
            with patch.object(route, "Timer") as timer, patch.object(route, "Event") as event, \
                 patch.object(route, "perf_counter", return_value=6 if late else 2), \
                 patch.object(route.subprocess, "Popen") as process:
                timer.side_effect = lambda _, callback: type("Watch", (), {
                    "start": staticmethod(callback), "cancel": lambda self: None,
                    "join": lambda self: None})()
                child = process.return_value.__enter__.return_value

                def write(*args, stdout, **kwargs):
                    def wait(seconds):
                        if extra and event.return_value.wait.call_count == 1:
                            stdout.write(extra)
                            stdout.flush()
                            return False
                        return not late
                    event.return_value.wait.side_effect = wait
                    stdout.write(prefix)
                    stdout.flush()
                    child.wait.side_effect = lambda: (stdout.write(b"s UNSATISFIABLE\n"), 20)[1]
                    return process.return_value

                process.side_effect = write
                status, _, stats = route.attempt(engine, "input", folder, 1, 0,
                    completion_deadline=5, proof_deadline=proof, binary_deadline=3)
                self.assertEqual(status == "TIMEOUT", child.kill.called)
                return status, stats

    def test_deadlines(self):
        marker = b"c proof-ready\n"
        self.assertEqual(self.attempt(marker), ("UNSAT", {"proof_extension": 1}))
        self.assertEqual(self.attempt(marker, late=True), ("TIMEOUT", {"proof_extension": 1}))
        for raw in (b"", marker[:-1], b"c proof-ready extra\n",
                    b"unrelated\n" + marker, b"c proof-ready\r"):
            self.assertEqual(self.attempt(raw), ("TIMEOUT", {}))
        self.assertEqual(self.attempt(marker, engine="cadical"), ("TIMEOUT", {}))
        self.assertEqual(self.attempt(marker, proof=0), ("TIMEOUT", {}))
        self.assertEqual(self.attempt(b"c binary-ready\r\n" + marker),
                         ("UNSAT", {"proof_extension": 1}))
        self.assertEqual(self.attempt(b"c transport-ready\n" + marker),
                         ("UNSAT", {"planning_extension": 1}))
        self.assertEqual(self.attempt(b"c binary-ready\n", extra=marker),
                         ("UNSAT", {"binary_extension": 1, "proof_extension": 1}))

    def test_budget(self):
        with TemporaryDirectory() as d, patch.object(route, "attempt") as attempt, \
             patch.object(route, "perf_counter", return_value=1):
            attempt.return_value = ("TIMEOUT", 1.2, {})
            root = Path(d)
            for x in (-1, float("inf"), float("nan")):
                with self.assertRaises(ValueError):
                    route.solve(__file__, root/"bad", backend="none", proof_ms=x)
            route.solve(__file__, root/"run", backend="none", seconds=.2)
            self.assertEqual(attempt.call_args.kwargs["proof_deadline"], 1.2)
            self.assertFalse((root/"run/front").exists())
            route.solve(__file__, root/"default", backend="none", seconds=10)
            self.assertEqual(attempt.call_args.kwargs["proof_deadline"], 6)
            self.assertEqual(attempt.call_args.args[3], 1.1)
            route.solve(__file__, root/"legacy", backend="none", proof_ms=1000)
            self.assertEqual(attempt.call_args.kwargs["proof_deadline"], 2)

    def test_cli_default(self):
        with patch.object(route, "solve", return_value={"stages": [], "status":"UNKNOWN"}) as solve, \
             patch.object(route.sys, "argv", ["atlas", __file__]), patch("builtins.print"):
            self.assertEqual(route.main(), 0)
            self.assertEqual(solve.call_args.kwargs["proof_ms"], 5000)
