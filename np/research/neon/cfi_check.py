"""Replay the archived LRAT certificate. Requires only Python and lrat-check."""
import argparse
import hashlib
import lzma
from pathlib import Path
import subprocess
import tempfile

INPUT = "7f0930ded4fc4d1e1d93825b075117ae09b81074baaa785f67640d0b4958840e"
TRACE = "46e7f7ea9b067bef03b15e8d30344495911de75856727f7b5dda10f64547a463"
ARCHIVE = "38a018d2d9d5802906cc460016f9543e5dc5bbb505d13ffa472207fd786aa9b2"


def check(path,expected):
    with path.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=expected:
            raise ValueError(f"SHA-256 mismatch on {path.name}")


def unpack(proof):
    compressed = Path(__file__).with_name("cfi_original.lrat.xz")
    check(compressed,ARCHIVE)
    with lzma.open(compressed,"rb") as src, proof.open("xb") as dst:
        while chunk := src.read(1024*1024):
            dst.write(chunk)
    check(proof,TRACE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf",type=Path,help="uncompressed original DIMACS")
    parser.add_argument("checker",type=Path,help="path to a trusted lrat-check executable")
    args = parser.parse_args()
    check(args.cnf,INPUT)
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp)/"cfi.lrat"
        unpack(proof)
        result = subprocess.run([args.checker.resolve(),args.cnf,proof],timeout=300,capture_output=True)
        if result.returncode or b"c VERIFIED" not in result.stdout.splitlines():
            raise ValueError(f"LRAT replay failed: {result.stdout[-300:]!r} {result.stderr[-300:]!r}")
        print(result.stdout.decode("ascii").strip())


if __name__=="__main__":
    main()
