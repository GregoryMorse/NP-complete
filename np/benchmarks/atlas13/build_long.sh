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
python3 -m np.native_sat.rewrite.build &
rew=$!
build_front () {
    local src=$1 out=$2
    local units=()
    for f in "$src"/*.cpp; do
        if [ "${f##*/}" != domains.cpp ]; then units+=("$f"); fi
    done
    "$CXX" -std=c++17 -Wall -Wextra -Wpedantic -O2 -DNDEBUG -DNBUILD -DNUNLOCKED \
        -DATLAS_FRONT_ONLY "${units[@]}" -o "$out" -pthread
}
build_front "$PWD/np/native_sat" np/tmp/native-sat-v1/atlas-front &
front=$!
build_front "$PWD/old/np/native_sat" old/bin/atlas-front &
old=$!
"$CXX" -std=c++17 -Wall -Wextra -Wpedantic -O3 "$PWD/old/np/native_sat/rewrite/rewrite.cpp" -o old/bin/atlas-rewrite
for pid in "$dep" "$refs" "$rew" "$front" "$old"; do wait "$pid"; done
sha256sum old/bin/atlas-* np/tmp/native-sat-v1/{atlas-*,cadical,lrat-check,drat-trim} np/tmp/blind25/*-solver
