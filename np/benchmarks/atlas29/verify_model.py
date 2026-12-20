"""Check a saved assignment against one original DIMACS file, without a solver."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path


def read(name):
    return json.loads(Path(__file__).with_name(name+".json").read_bytes())


def check(data, case, assignment):
    if sha256(data).hexdigest() != case["sha256"]:
        raise ValueError("wrong formula bytes")
    n, m = case["n"], case["m"]
    packed = bytes.fromhex(assignment)
    if len(packed) != (n+7)//8 or int.from_bytes(packed, "little") >> n:
        raise ValueError("wrong assignment length or padding")
    header, satisfied, pending, count = False, False, False, 0
    for line in data.splitlines():
        words = line.split()
        if not words or words[0] == b"c":
            continue
        if not header:
            if words[:2] != [b"p", b"cnf"] or list(map(int,words[2:])) != [n,m]:
                raise ValueError("wrong DIMACS header")
            header = True
            continue
        if words[0] == b"%":
            break
        for lit in map(int,words):
            if not lit:
                if not satisfied:
                    raise ValueError(f"false clause {count+1}")
                count += 1
                pending = satisfied = False
                continue
            if abs(lit) > n:
                raise ValueError("variable outside header")
            idx = abs(lit)-1
            pending = True
            satisfied |= ((packed[idx//8] >> (idx%8)) & 1) == (lit > 0)
    if not header or pending or count != m:
        raise ValueError("incomplete clause stream")
    return count


def verify(file, version):
    data = file.read_bytes()
    if data.startswith(b"\xfd7zXZ\x00"):
        packed = sha256(data).hexdigest()
        if not any(case["xz_sha256"] == packed for shard in (0,1)
                   for case in read(f"inputs{shard}")["instances"]):
            raise ValueError("unrecognized compressed file")
        data = lzma.decompress(data)
    h = sha256(data).hexdigest()
    if version == "visits":
        item = read("visits")
        case, = [c for c in read("inputs1")["instances"] if c["gbd"] == item["gbd"]]
        count = check(data, case, item["replay"]["assignment_le"])
        return f"{case['gbd']} verified SAT on all {count} original clauses"
    for shard in (0,1):
        for case in read(f"inputs{shard}")["instances"]:
            if case["sha256"] != h:
                continue
            for record in read(f"replay{shard}")["records"]:
                answer = record.get(version,{})
                if record["gbd"] == case["gbd"] and answer.get("status") == "SAT":
                    count = check(data,case,answer["assignment_le"])
                    return f"{case['gbd']} verified SAT on all {count} original clauses"
            raise ValueError(f"no saved SAT assignment from version {version}")
    raise ValueError("not a panel formula")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="original .cnf or .cnf.xz")
    parser.add_argument("--version", choices=("26","27","visits"), default="27")
    args = parser.parse_args()
    print(verify(args.file, args.version))
