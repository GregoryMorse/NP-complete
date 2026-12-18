"""Build the opt-in rewrite tool independently of both CDCL backends."""
import os
from pathlib import Path
import shutil
import subprocess

from np.optimality.memory import limit_memory
from ..build import EXE, WORK

BINARY = WORK / ("atlas-rewrite"+EXE)


if __name__ == "__main__":
    limit_memory(1800)
    WORK.mkdir(parents=True, exist_ok=True)
    cxx = os.environ.get("CXX", "g++")
    if os.name == "nt" and not shutil.which(cxx):
        os.environ["PATH"] = r"C:\msys64\ucrt64\bin;" + os.environ["PATH"]
    subprocess.run([cxx, "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-O3",
                    Path(__file__).with_name("rewrite.cpp"), "-o", BINARY,
                    *(["-static"] if os.name == "nt" else [])], check=True)
