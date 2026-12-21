#!/bin/bash
set -eu
export SOURCE_DATE_EPOCH=1797552000
build() {
    (
        cd "$1"
        export CXXFLAGS="-std=c++17 -O2 -Wall -Wextra -Wpedantic -DNDEBUG -DNBUILD -DNUNLOCKED -DATLAS_FRONT_ONLY"
        mkdir -p compiler
        printf '#!/bin/sh\nexec /usr/bin/g++ "-ffile-prefix-map=$PWD=/atlas" "$@"\n' > compiler/g++
        chmod 700 compiler/g++
        export CXX="$PWD/compiler/g++"
        nice -n 15 python3 -B -m np.native_sat.build --frontend-only
        cp np/tmp/native-sat-v1/atlas-front "$2"
        "$CXX" $CXXFLAGS -I np/native_sat np/benchmarks/atlas33/census.cpp \
          np/native_sat/parity.cpp -o "$3"
    )
}
build old ../old-front ../old-probe &
base=$!
build . new-front new-probe
wait "$base"
/usr/bin/gcc "-ffile-prefix-map=$PWD=/atlas" -O2 -std=gnu99 \
    "$PWD/np/tmp/native-sat-v1/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c" -o checker
sha256sum old-front new-front old-probe new-probe checker
