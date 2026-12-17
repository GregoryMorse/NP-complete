"""Protocol and negative checks. No solvers or network needed."""
import io
import lzma
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from np.benchmarks.blind25 import data
from . import cache, report


class ArchiveTests(unittest.TestCase):
    def test_locked_stream(self):
        large = max(report.read("inputs")["instances"], key=lambda x: x["bytes"])
        for key in ("bytes", "xz_bytes"):
            with self.assertRaises(ValueError):
                cache.prepare_large(dict(large, **{key: 8_000_000_001}))
        with tempfile.TemporaryDirectory() as folder, patch.object(data, "WORK", Path(folder)):
            path = data.cnf("test")
            path.parent.mkdir()
            path.with_suffix(".cnf.xz").write_bytes(lzma.compress(b"p cnf 1 1\n1 0\n"))
            lock = data.fetch("test", None, False)
            path.unlink()
            with self.assertRaisesRegex(ValueError, "size budget"):
                cache.prepare_large(dict(lock, bytes=lock["bytes"] - 1))
            self.assertFalse(path.exists())
            blob = path.with_suffix(".cnf.xz").read_bytes()
            path.with_suffix(".cnf.xz").unlink()
            with patch.object(cache, "urlopen", return_value=io.BytesIO(blob)):
                cache.prepare_large(lock)
            self.assertEqual(data.fetch("test", lock, False), lock)

    def test_frozen_hashes(self):
        self.assertEqual(report.sha(report.HERE / "freeze.json"),
                         "a8594ebdb0b8d82c30e1e4a7a08e850a9d2d6b51e52f5ab43bae97f3185d9511")
        self.assertEqual(report.sha(report.HERE / "inputs.json"),
                         "5c4aa2b08ffd1b76c9e16e37ad1eef2e50739648e780edc426bc615df1e932f4")
        for name, digest in {
            "fresh": "26129fd2514d7898b5a55ba72cf27bbf313d3494e48bea3a11b42e29de81888c",
            "handoff": "f804b2295afaa429c9cab0f9044eaadd6529253700d3e7fb99433a6245d1a5ec",
            "screen": "c187d8d0b77e48089106d6aeb02bfe87dc108bf417f84fd614551246485d4ab2",
        }.items():
            self.assertEqual(report.sha(report.HERE / f"{name}.json"), digest)

    def test_reject_mutations(self):
        regression, _ = report.populations()
        source = report.read("regression")
        read = report.read
        for change in ({"seed": 10}, {"cpu": -1}, {"status": "UNVERIFIED"},
                       {"proof_sha256": ""}, {"par2": 0}):
            candidate = deepcopy(source)
            target = next(x for x in candidate["records"] if x["status"] == "UNSAT")
            target.update(change)
            with self.subTest(change=change), patch.object(
                    report, "read", lambda key: candidate if key == "regression" else read(key)):
                with self.assertRaises(ValueError):
                    report.validate("regression", regression)

    def test_archive(self):
        self.assertEqual(report.generate().encode(), (report.HERE / "RESULTS.md").read_bytes())
