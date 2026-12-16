"""Build the two pinned C engines locally with the same GCC as Atlas."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import urllib.request

from np.native_sat.build import EXE, sha
from np.optimality.memory import limit_memory, peak_memory
from .data import WORK

SOURCES = {
    "kissat": ("kissat.tar.gz", "https://codeload.github.com/arminbiere/kissat/tar.gz/refs/tags/rel-4.0.4",
               "bfe93eaa6323b48011e4b1fcf74b3f2e20f9de544767e728009e5b2018296193", "4.0.4"),
    "ae": ("ae.tar.xz", "https://satcompetition.github.io/2025/downloads/solvers/main/AE_kissat2025_MAB.tar.xz",
           "069cc73be6ca20e2d1f22cf63dec858026deab041bf3b98bfa20c6676697013c", "4.0.2"),
}
KISSAT_COMMIT = "8af8e56f174b778aef3aa45af9f739b2a5f492c2"


def binary(engine):
    return WORK / (engine + "-solver" + EXE)


def unpack(name, fetch):
    filename, url, digest, version = SOURCES[name]
    archive = WORK/filename
    if not archive.is_file() and fetch:
        with urllib.request.urlopen(url,timeout=90) as f:
            data = f.read(40_000_000)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"unrecognized {name} download")
        with archive.open("xb") as f:
            f.write(data)
    if sha(archive) != digest:
        raise ValueError(f"{name} source archive changed")
    root = WORK/(name+"-src")
    root.mkdir(exist_ok=True)
    names = []
    with tarfile.open(archive) as source:
        if name == "kissat" and source.pax_headers.get("comment") != KISSAT_COMMIT:
            raise ValueError("unexpected upstream commit")
        for member in source:
            if not member.isfile():
                continue
            path = member.name.split("/")[1:]
            if path == ["LICENSE"]:
                (root/"LICENSE").write_bytes(source.extractfile(member).read())
            if len(path) != 2 or path[0] != "src" or not re.fullmatch(r"[a-zA-Z0-9_-]+\.[ch]",path[1]):
                continue
            file = root/path[1]
            data = source.extractfile(member).read()
            # No POSIX alarm facility on native Windows. Enforce all
            # deadlines externally, never via Kissat's --time option.
            if os.name == "nt" and file.name == "handle.c":
                data = data[:data.index(b"static volatile bool caught_alarm;")]
                data += (b"void kissat_init_alarm(void (*handler)(void)) { (void)handler; }\n"
                         b"void kissat_reset_alarm(void) {}\n")
            if os.name == "nt" and file.name == "application.c":
                data = data.replace(b"alarm (val);", b"abort ();").replace(b"alarm (0);", b"(void)0;")
            file.write_bytes(data)
            if file.suffix == ".c":
                names.append(file)
    return root, sorted(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    memory = limit_memory(1800)
    WORK.mkdir(exist_ok=True, parents=True)
    cc = os.environ.get("CC", "gcc")
    if os.name == "nt" and not shutil.which(cc):
        os.environ["PATH"] = r"C:\msys64\ucrt64\bin;" + os.environ["PATH"]
    version = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
    flags = ["-O2", "-DNDEBUG", "-DQUIET", "-std=gnu11"]
    if os.name == "nt":
        flags.append("-mno-ms-bitfields")
    results = dict(compiler=version, flags=flags, memory=memory, engines={})
    print(version, flush=True)
    for name in SOURCES:
        root, files = unpack(name, args.fetch)
        _, url, digest, release = SOURCES[name]
        (root/"build.h").write_text(
            f'#define VERSION "{release}"\n#define ID "{digest[:16]}"\n'
            f'#define COMPILER "{version}"\n#define BUILD "blind25"\n', encoding="ascii")
        h = hashlib.sha256((version + repr(flags)).encode())
        for header in sorted(root.glob("*.h")):
            h.update(header.read_bytes())
        stamp = h.digest()

        def compile_one(file):
            target = root/(file.stem+"-"+hashlib.sha256(stamp+file.read_bytes()).hexdigest()[:16]+".o")
            if not target.is_file():
                subprocess.run([cc, *flags, "-c", file, "-o", target], check=True)
            return target

        with ThreadPoolExecutor(2) as pool:
            objects = list(pool.map(compile_one, files))
        libs = ["-static"] if os.name == "nt" else []
        subprocess.run([cc, *objects, *libs, "-lm", "-o", binary(name)], check=True)
        reported = subprocess.check_output([binary(name),"--version"],text=True).strip()
        if release not in reported:
            raise ValueError(reported)
        results["engines"][name] = dict(version=reported, source=url, archive_sha256=digest,
                                        sha256=sha(binary(name)), units=len(files))
        print(name, results["engines"][name], flush=True)
    results["peak_bytes"] = peak_memory()
    (WORK/"build.json").write_text(json.dumps(results,indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
