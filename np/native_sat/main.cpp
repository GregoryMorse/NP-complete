#include "atlas.hpp"
#include "cadical.hpp"

#include <charconv>
#include <climits>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace atlas {
namespace {
int integer(std::string_view word) {
    int value;
    auto end = word.data() + word.size();
    auto r = std::from_chars(word.data(), end, value);
    if (r.ec != std::errc{} || r.ptr != end || value == INT_MIN)
        throw std::invalid_argument("invalid DIMACS integer");
    return value;
}

Formula read(std::istream &input) {
    Formula p;
    Row row;
    std::string line;
    int count = -1;
    const char *spaces = " \t\r\n\f\v";
    while (std::getline(input, line)) {
        auto i = line.find_first_not_of(spaces);
        if (i == std::string::npos || line[i] == 'c') continue;
        if (line[i] == '%') break;
        if (line[i] == 'p') {
            std::istringstream header(line);
            std::string label, kind, extra;
            if (count != -1 || !(header >> label >> kind >> p.vars >> count) ||
                label != "p" || kind != "cnf" || p.vars < 0 || p.vars > 100000000 ||
                count < 0 || header >> extra) throw std::invalid_argument("invalid header");
            continue;
        }
        if (count < 0) throw std::invalid_argument("missing header");
        while (i != std::string::npos) {
            size_t end = line.find_first_of(spaces,i);
            int l = integer(std::string_view(line).substr(i,end-i));
            if (std::abs(l) > p.vars) throw std::invalid_argument("literal out of range");
            if (l) row.push_back(l);
            else { p.rows.emplace_back(); p.rows.back().swap(row); }
            i = line.find_first_not_of(spaces,end);
        }
    }
    if (input.bad() || count < 0 || !row.empty() || p.rows.size() != size_t(count))
        throw std::invalid_argument("incomplete or inconsistent DIMACS input");
    return p;
}

int solve(int argc, char **argv) {
    Options opt;
    const char *file = nullptr, *path = nullptr;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--help") {
            std::cout << "atlas-sat [--plain] [--no-affine] [--no-hall] [--no-guide] "
                         "[--seed=N] INPUT.cnf|- [NEW-PROOF.drat]\n";
            return 0;
        } else if (arg == "--version") {
            std::cout << "Atlas SAT 0.1 / " << CaDiCaL::Solver::signature() << '\n';
            return 0;
        } else if (arg == "--plain") opt.affine = opt.guide = opt.hall = false;
        else if (arg == "--no-affine") opt.affine = false;
        else if (arg == "--no-hall") opt.hall = false;
        else if (arg == "--no-guide") opt.guide = false;
        else if (arg.rfind("--seed=",0) == 0) {
            opt.seed = integer(arg.substr(7));
            if (opt.seed > 2000000000u) throw std::invalid_argument("seed out of range");
        } else if (arg != "-" && arg[0] == '-') throw std::invalid_argument("unknown option " + arg);
        else if (!file) file = argv[i];
        else if (!path) path = argv[i];
        else throw std::invalid_argument("too many files");
    }
    if (!file) throw std::invalid_argument("input required, see --help");
    std::ifstream input;
    if (std::string(file) != "-") {
        input.open(file);
        if (!input) throw std::runtime_error("cannot open input");
    }
    auto p = read(input.is_open() ? input : std::cin);
    FILE *proof = path ? std::fopen(path, "wbx") : nullptr;
    if (path && !proof) throw std::runtime_error("proof file must be new and writable");
    Stats s;
    Model m;
    const bool hit = opt.affine && affine_model(p,m,s,opt.seed);
    if (!hit && s.inputs) std::cout << "c proposal inputs " << s.inputs << " forms " << s.forms
                                   << " hypotheses " << s.hypotheses << " completions " << s.completions << std::endl;
    int status = hit ? 10 : search(p,opt,m,s,proof,path);
    if (proof) {
        // Explicit empty input clauses can make CaDiCaL's trace empty.
        if (status == 20 && std::any_of(p.rows.begin(), p.rows.end(), [](const Row &r){return r.empty();}))
            std::fputs("0\n",proof);
        bool failed = std::ferror(proof);
        if (std::fclose(proof) || failed) throw std::runtime_error("proof write failed");
    }
    if (status == 10 && !p.accepts(m)) throw std::logic_error("model failed original formula");
    std::cout << "c path " << (hit ? "affine" : s.hall ? "hall" : "cdcl")
              << " parity " << s.parity << " inputs " << s.inputs << " forms " << s.forms
              << " hypotheses " << s.hypotheses << " completions " << s.completions
              << " groups " << s.groups << " columns " << s.columns << " hall " << s.hall
              << " proof_steps " << s.proof_steps << " guided " << s.guided
              << " conflicts " << s.conflicts << " decisions " << s.decisions << '\n';
    std::cout << "s " << (status == 10 ? "SATISFIABLE" : status == 20 ? "UNSATISFIABLE" : "UNKNOWN") << '\n';
    if (status == 10) {
        std::cout << 'v';
        for (int i = 1; i <= p.vars; ++i) {
            if (i > 1 && (i-1)%64 == 0) std::cout << "\nv";
            std::cout << ' ' << (m[i] > 0 ? i : -i);
        }
        std::cout << " 0\n";
    }
    return status;
}
} // namespace
} // namespace atlas

int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    try { return atlas::solve(argc,argv); }
    catch (const std::exception &e) {
        std::cerr << "atlas-sat: " << e.what() << '\n';
        return 1;
    }
}
