#!/usr/bin/env bash
# Run from the repository root in a disposable Linux checkout.
# Requires the pinned build.py --dependencies-only and --frontend-only builds.
set -eu
ulimit -c 0
ulimit -v 9600000
d=np/benchmarks/atlas28
w=np/tmp/native-sat-v1
python3 -B - <<'PY'
from pathlib import Path
from np.benchmarks.atlas08.panel import get, cnf
from np.benchmarks.atlas28.puzzle import snapshot
for key in ("ceed053b","889b6d29","02f6ca52"):
    meta=snapshot(key)
    got=get({"gbd":meta["gbd"]})
    if any(meta[k]!=got[k] for k in ("n","m","sha256","xz_sha256")):
        raise ValueError("unrecognized input")
    Path(key+".cnf").symlink_to(cnf(meta["gbd"]).resolve())
PY
python3 -B -m np.benchmarks.atlas28.puzzle > puzzle.json
for prog in functional replay; do
    g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic "$d/$prog.cpp" -o "$prog"
done
python3 -B -m np.benchmarks.atlas28.controls
obj=$(find "$w" -name cadical.o -printf '%h\n')
test -d "$obj"
g++ -std=c++17 -O2 -I"$w/6b3d70b9ce00ecbce3f829bab76d185f0e92618c" "$d/load.cpp" \
    $(find "$obj" -name '*.o' ! -name cadical.o) -o import

bounded_run() {
    # Only failures with an explicit timeout or OOM status are accepted
    # by verification.py. Successful solves need full answer validation.
    systemd-run --user --pipe --wait --collect -p MemoryMax=4000000000 \
        -p MemorySwapMax=0 -p RuntimeMaxSec=64s -p WorkingDirectory="$PWD" \
        /usr/bin/time -v timeout -k 1 60 "$w/cadical" -q --lrat --seed=0 \
        "$1.cnf" "$2.cdcl" >"$2.out" 2>"$2.log" || true
}
bounded_run 02f6ca52 raw
/usr/bin/time -f "%e %M" -o 02f6ca52.load ./import 02f6ca52.cnf
for name in 889b6d29 02f6ca52; do
    for mode in units both; do
        key=v2-$name-$mode
        /usr/bin/time -f "%e %M" -o "$key.cost" \
            ./functional "$name.cnf" "$mode" "$key" > "$key.report"
        /usr/bin/time -f "%e %M" -o "$key.checktime" \
            ./replay "$name.cnf" "$key" > "$key.check"
        if test "$name" = 02f6ca52; then
            /usr/bin/time -f "%e %M" -o "$key.load" ./import "$key.cnf"
        fi
        bounded_run "$key" "$key"
    done
done
python3 -B -m np.benchmarks.atlas28.verification > verification.json
