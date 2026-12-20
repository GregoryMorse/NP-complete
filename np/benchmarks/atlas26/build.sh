#!/bin/bash
# Run in a clean tree of the current revision, with the control sources under old/.
set -euo pipefail
export SOURCE_DATE_EPOCH=1797552000 PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
mkdir -p compiler old/bin np/tmp/native-sat-v1
for tool in gcc g++; do
    printf '#!/bin/sh\nexec /usr/bin/%s "-ffile-prefix-map=$PWD=/atlas" "$@"\n' "$tool" > compiler/"$tool"
    chmod 700 compiler/"$tool"
done
export CC="$PWD/compiler/gcc" CXX="$PWD/compiler/g++"
python3 -m np.native_sat.build --dependencies-only &
dep=$!
python3 -m np.benchmarks.blind25.build &
refs=$!
python3 -m np.native_sat.build --frontend-only &
front=$!
(
    export PYTHONPATH="$PWD"
    cd old
    python3 -m np.native_sat.build --frontend-only
    cp np/tmp/native-sat-v1/atlas-front bin/
) &
prev=$!
for pid in "$dep" "$refs" "$front" "$prev"; do wait "$pid"; done
sha256sum old/bin/atlas-front np/tmp/native-sat-v1/{atlas-*,cadical,lrat-check,drat-trim} np/tmp/blind25/*-solver
