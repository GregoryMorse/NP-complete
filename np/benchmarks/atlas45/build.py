"""Compile against the byte-pinned census reader and extractor."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).parent


def build(dest, unit="sweep"):
    src = ROOT.parent/"atlas44/census.cpp"
    if sha256(src.read_bytes()).hexdigest() != "d86ffce513703ff168e09bda0175e37c1d48cfce07d59b3ba5271cbe03687b1d":
        raise RuntimeError("gate extractor changed")
    body = src.read_text().split("int main(")[0]
    with tempfile.TemporaryDirectory() as name:
        (Path(name)/"gates.inc").write_text(body)
        subprocess.run([os.environ.get("CXX","g++"),"-std=c++17","-Wall","-Wextra","-Wpedantic",
                        "-O3","-I",name,"-I",src.parent,ROOT/(unit+".cpp"),"-o",dest],check=True)


if __name__=="__main__":
    build(Path("sweep"))
    build(Path("cuts"),"cuts")
