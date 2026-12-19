"""Shorter conflict horizon with a longer actual scan budget for the large case."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import choice


def lane(index):
    ctrl, active = [("observe0","root"), ("observe4","depth4"), ("observe8","depth8")][index]
    k = "7fe153ce"
    inp = choice.inputs()[k]
    if choice.sha(choice.base.cnf(inp["gbd"]))!=inp["sha256"]:
        raise RuntimeError("digest mismatch")
    return [choice.attempt(k,inp,mode,58+index,cap=8000000) for mode in (active,ctrl)]


if __name__=="__main__":
    choice.base.capacity()
    choice.SECONDS = 150
    choice.CONFLICTS = 10500
    with ThreadPoolExecutor(3) as pool:
        cases = [x for part in pool.map(lane,range(3)) for x in part]
    choice.base.save(Path("sudoku.json"), dict(binary=choice.sha(choice.EXE),seconds=choice.SECONDS,
                     budget=choice.CONFLICTS, cases=cases))
