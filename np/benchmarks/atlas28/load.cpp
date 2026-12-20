// Matched import-only RSS control for the linked-list verification inputs.
#include "cadical.hpp"
#include <cstdio>

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    CaDiCaL::Solver solver;
    solver.set("quiet",1);
    if (!solver.set("lrat",1) || !solver.trace_proof("/dev/null")) return 1;
    int n=0;
    if (solver.read_dimacs(argv[1],n)) return 1;
    std::printf("loaded %d variables\n",n);
}
