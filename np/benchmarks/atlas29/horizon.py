"""Single post-score cap ablation. Build only in a fresh scratch directory."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path.cwd()
WIDE = ROOT / "wider"
SOURCE = ROOT / "np/native_sat"


def build(directory=WIDE, filename="transport_proof.hpp", old=b"horizon<=40", new=b"horizon<=48"):
    if directory.exists():
        raise FileExistsError(directory)
    dst = directory / "np/native_sat"
    shutil.copytree(SOURCE, dst, ignore=shutil.ignore_patterns("__pycache__"))
    (directory/"np/__init__.py").touch()
    (directory/"np/optimality").mkdir()
    shutil.copyfile(ROOT/"np/optimality/memory.py", directory/"np/optimality/memory.py")
    header = dst / filename
    data = header.read_bytes()
    if data.count(old) != 1:
        raise ValueError("unexpected source revision")
    header.write_bytes(data.replace(old,new))
    env = dict(os.environ, PYTHONPATH=str(ROOT), CC=str(ROOT/"compiler/gcc"),
               CXX=str(ROOT/"compiler/g++"), SOURCE_DATE_EPOCH="1797552000")
    subprocess.run([sys.executable, "-B", "-m", "np.native_sat.build", "--frontend-only"],
                   cwd=directory, env=env, check=True)


if __name__ == "__main__":
    build()
