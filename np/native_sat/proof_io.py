"""Bounded cache advice and independent replay for binary solver outputs."""
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Event, Thread
from time import perf_counter

from .bench import checker, verify_lrat
from .build import WORK, EXE

DECODER = WORK/("atlas-decode"+EXE)
BLOCK = 64 << 20
MODES = ("auto","text","binary","binary-drop")


def policy(engine, mode):
    if mode not in MODES:
        raise ValueError(f"unknown proof mode {mode}")
    if engine=="front":
        return "text"
    if mode=="auto":
        if engine=="cadical" and not DECODER.is_file():
            return "text"  # compatibility with builds predating the decoder
        return "binary-drop"
    return mode


def advise(path, offset):
    """Flush and advise only new, complete blocks of the private proof."""
    try:
        end = path.stat().st_size//BLOCK*BLOCK
    except FileNotFoundError:
        return offset
    if end>offset:
        with path.open("r+b",buffering=0) as f:
            os.fdatasync(f.fileno())
            os.posix_fadvise(f.fileno(),offset,end-offset,os.POSIX_FADV_DONTNEED)
        return end
    return offset


def wait(child, path, stats):
    """Keep the deadline watchdog alive. Advice failure cannot change a result."""
    stats["advised"]=0
    if not all(hasattr(os,k) for k in ("fdatasync","posix_fadvise","POSIX_FADV_DONTNEED")):
        stats["advice_unavailable"]=1
        return child.wait()
    done=Event()

    def monitor():
        try:
            while not done.wait(0.25):
                stats["advised"]=advise(path,stats["advised"])
        except OSError as exc:
            stats["advice_error"]=exc.errno or -1

    thread=Thread(target=monitor)
    thread.start()
    try:
        return child.wait()
    finally:
        done.set()
        thread.join()


def check(src, proof, lrat, seconds):
    """The check budget includes decoding. Original CNF is always the checker input."""
    if not lrat:
        p = subprocess.run([checker(False),src,proof,"-i"],capture_output=True,timeout=seconds)
        lines=p.stdout.splitlines()
        trivial=p.returncode==1 and b"c trivial UNSAT" in lines
        if b"s VERIFIED" not in lines or (p.returncode and not trivial):
            raise ValueError(f"binary DRAT replay failed: {p.stdout[-320:]!r}")
        return {}
    first=perf_counter()
    with src.open("rb") as f:
        header=next((line.split() for line in f if line.lstrip().startswith(b"p")),[])
    if len(header)!=4 or header[:2]!=[b"p",b"cnf"] or int(header[3])<=0:
        raise ValueError("invalid input clause count")
    with tempfile.TemporaryDirectory(dir=proof.parent) as tmp:
        text=Path(tmp)/"proof.lrat"
        with proof.open("rb") as f,text.open("xb") as out:
            subprocess.run([DECODER,str(int(header[3]))],stdin=f,stdout=out,check=True,timeout=seconds)
        elapsed=perf_counter()-first
        if elapsed>=seconds:
            raise subprocess.TimeoutExpired("LRAT decoding",seconds)
        verify_lrat(src,text,timeout=seconds-elapsed)
        return dict(decode_seconds=elapsed,decoded_bytes=text.stat().st_size)
