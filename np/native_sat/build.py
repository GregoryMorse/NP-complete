"""Build the common native library, reference CLI, Atlas SAT and proof checker."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import urllib.request

from np.optimality.memory import limit_memory, peak_memory

HERE = Path(__file__).resolve().parent
WORK = HERE.parent / "tmp" / "native-sat-v1"
ARCHIVES = HERE.parent / "tmp" / "competition-native"
EXE = ".exe" if os.name == "nt" else ""
CADICAL = "6b3d70b9ce00ecbce3f829bab76d185f0e92618c"
CHECKER = "2e3b2dc0ecf938addbd779d42877b6ed69d9a985"
PINS = [
    ("cadical-3.1.0.tar.gz", "arminbiere/cadical", "refs/tags/rel-3.1.0",
     "187fb83106e8d7964f1d409ebf056f3853105c2a8ec32427472eff734c9ccb01", CADICAL),
    ("drat-pinned.tar.gz", "marijnheule/drat-trim", CHECKER,
     "a75e5a2072fa5a5493ee8504067661c6b452d45a32f889ac5b2c9470c227b58c", CHECKER),
]


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sources(pin, fetch):
    name, project, revision, digest, commit = pin
    archive = ARCHIVES / name
    if not archive.exists() and fetch:
        ARCHIVES.mkdir(exist_ok=True, parents=True)
        url = f"https://codeload.github.com/{project}/tar.gz/{revision}"
        with urllib.request.urlopen(url, timeout=60) as f:
            data = f.read(12_000_000)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"unrecognized archive {name}")
        archive.write_bytes(data)
    if not archive.exists():
        raise FileNotFoundError(f"{archive} missing, build once with --fetch")
    if sha(archive) != digest:
        raise ValueError(f"SHA256 mismatch for {name}")
    root = WORK / commit
    root.mkdir(exist_ok=True, parents=True)
    with tarfile.open(archive) as t:
        if t.pax_headers.get("comment") != commit:
            raise ValueError(f"unexpected commit in {name}")
        for m in t:
            parts = m.name.split("/")[1:]
            if not m.isfile() or not parts or ".." in parts:
                continue
            if (len(parts) == 2 and parts[0] == "src") or parts in (["LICENSE"], ["drat-trim.c"], ["lrat-check.c"]):
                # Only read regular files from digest-pinned upstream archives.
                file = root / parts[-1]
                data = t.extractfile(m).read()
                # LRAT numbers all input clauses before derived clauses.
                # Expose the exact reservation used by the pinned DIMACS
                # parser so the add() API can honor the same convention.
                if file.name == "cadical.hpp":
                    token = b"  int vars () const;"
                    if data.count(token) != 1:
                        raise ValueError("unexpected CaDiCaL interface")
                    data = data.replace(token, token + b"\n  void reserve_input_ids (int count);")
                if file.name == "solver.cpp":
                    data += (b"\nvoid CaDiCaL::Solver::reserve_input_ids (int count) {\n"
                             b"  internal->reserve_ids (count);\n}\n")
                # Windows is LLP64. The walk union must use its 64-bit pointer
                # layout even when unsigned long is 32 bits. Apply to both CLIs.
                if os.name == "nt" and file.name in ("walk.hpp", "walk.cpp"):
                    data = data.replace(b"ULONG_MAX", b"UINTPTR_MAX")
                if os.name == "nt" and file.name == "cadical.cpp":
                    # The upstream CLI omits the POSIX alarm member on Windows.
                    data = data.replace(b"solver (0), time_limit (-1),", b"solver (0),")
                    data = data.replace(b"#ifndef QUIET\n  if (!res && Signal::received () == SIGALRM",
                                        b"#if !defined(QUIET) && !defined(_WIN32)\n  if (!res && Signal::received () == SIGALRM")
                if os.name == "nt" and file.name == "drat-trim.c":
                    # Windows text mode treats byte 0x1a as end-of-file.
                    old = b'S.proofFile = fopen (argv[2], "r");'
                    if data.count(old) != 2:
                        raise ValueError("unexpected DRAT input interface")
                    data = data.replace(old, b'S.proofFile = fopen (argv[2], "rb");')
                if not file.exists() or file.read_bytes() != data:
                    file.write_bytes(data)
    return root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--live-only", action="store_true", help="build the experimental LRAT inprocessor")
    modes.add_argument("--dependencies-only", action="store_true")
    modes.add_argument("--frontend-only", action="store_true", help="build without a CDCL dependency")
    args = parser.parse_args()
    limit_memory(1800)
    cc, cxx = os.environ.get("CC", "gcc"), os.environ.get("CXX", "g++")
    if os.name == "nt" and not shutil.which(cxx):
        os.environ["PATH"] = r"C:\msys64\ucrt64\bin;" + os.environ["PATH"]
    flags = ["-O2", "-DNDEBUG", "-DNBUILD", "-DNUNLOCKED"]
    if os.name == "nt":
        flags.append("-mno-ms-bitfields")
    libs = ["-static", "-lpsapi"] if os.name == "nt" else ["-pthread"]
    WORK.mkdir(parents=True, exist_ok=True)
    if not args.live_only:
        subprocess.run([cxx, "-std=c++17", *flags, HERE/"proof"/"decode.cpp",
                        "-o", WORK/("atlas-decode"+EXE), *libs], check=True)
    if args.frontend_only:
        core = sorted(p for p in HERE.glob("*.cpp") if p.name != "domains.cpp")
        subprocess.run([cxx, "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", *flags,
                        "-DATLAS_FRONT_ONLY", *core, "-o", WORK / ("atlas-front"+EXE), *libs], check=True)
        return
    src, checker = (sources(pin, args.fetch) for pin in PINS)
    version = subprocess.check_output([cxx, "--version"], text=True).splitlines()[0]
    print(version, flush=True)
    stamp = hashlib.sha256((version + repr(flags) + CADICAL + 'win-ptr1-reserve-ids1').encode()).hexdigest()[:14]
    obj = WORK / stamp
    obj.mkdir(exist_ok=True)

    def compile_unit(file):
        target = obj / (file.stem + ".o")
        if not target.exists() or file.stat().st_mtime_ns > target.stat().st_mtime_ns:
            cmd = [cc, "-std=gnu11"] if file.suffix == ".c" else [cxx, "-std=c++17"]
            subprocess.run([*cmd, *flags, "-c", file, "-o", target], check=True)
        return target

    files = sorted(p for p in src.iterdir() if p.suffix in (".cpp", ".c") and p.name != "mobical.cpp")
    with ThreadPoolExecutor(args.jobs) as pool:
        objects = list(pool.map(compile_unit, files))
    if args.live_only:
        objects.remove(obj / "cadical.o")
        core = [HERE / name for name in ("live/main.cpp", "hall.cpp", "dense_hall.cpp", "parity.cpp")]
        subprocess.run([cxx, "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", *flags,
                        "-I", src, *core, *objects, "-o", WORK / ("atlas-live"+EXE), *libs], check=True)
        return
    baseline = WORK / ("cadical" + EXE)
    subprocess.run([cxx, *objects, "-o", baseline, *libs], check=True)
    subprocess.run([baseline, "--version"], check=True)
    subprocess.run([cc, "-O2", "-std=gnu99", "-Dgetc_unlocked=getc", checker / "drat-trim.c",
                    "-o", WORK / ("drat-trim" + EXE)], check=True)
    subprocess.run([cc, "-O2", "-std=gnu99", checker / "lrat-check.c",
                    "-o", WORK / ("lrat-check" + EXE)], check=True)
    if not args.dependencies_only:
        objects.remove(obj / "cadical.o")
        subprocess.run([cxx, "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", *flags,
                        "-I", src, *sorted(HERE.glob("*.cpp")), *objects,
                        "-o", WORK / ("atlas-sat" + EXE), *libs], check=True)
    print("Peak job bytes", peak_memory())


if __name__ == "__main__":
    main()
