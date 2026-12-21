#include "completion.hpp"
#ifndef ATLAS_FRONT_ONLY
#include "cadical.hpp"
#endif

#include <charconv>
#include <climits>
#include <chrono>
#include <iostream>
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

int solve(int argc, char **argv) {
    Options opt;
#ifdef ATLAS_FRONT_ONLY
    bool front = true;
#else
    bool front = false;
#endif
    const char *file = nullptr, *path = nullptr, *order = nullptr;
    int width = -1;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--help") {
            std::cout << "atlas-sat [--frontend] [--width=0..20 [--order=FILE]] [--resume-only] [--checkpoint] [--no-tables] [--no-discovery] [--no-planning] [--no-packing] [--plain] [--no-affine] [--no-hall] [--guide] [--no-graph] [--phase] [--lrat] "
                         "[--stream] [--no-support] [--after=N] [--match-phase] [--parity-core] [--seed=N] INPUT.cnf|- [NEW-PROOF.drat]\n";
            return 0;
        } else if (arg == "--version") {
#ifdef ATLAS_FRONT_ONLY
            std::cout << "Atlas frontend 3.6-dev\n";
#else
            std::cout << "Atlas SAT 0.5 / " << CaDiCaL::Solver::signature() << '\n';
#endif
            return 0;
        } else if (arg.rfind("--width=",0)==0) {
            width=integer(arg.substr(8));
            if (width<0 || width>20) throw std::invalid_argument("width must be 0..20");
            front=true;
        } else if (arg.rfind("--order=",0)==0) {
            order=argv[i]+8;
        } else if (arg == "--plain") opt.affine = opt.guide = opt.hall = opt.graph = false;
        else if (arg == "--frontend") front = true;
        else if (arg == "--resume-only") opt.resume_only = true;
        else if (arg == "--checkpoint") opt.checkpoint = true;
        else if (arg == "--no-packing") opt.packing = false;
        else if (arg == "--no-planning") opt.planning = false;
        else if (arg == "--no-tables") opt.tables = false;
        else if (arg == "--no-discovery") opt.discover = false;
        else if (arg == "--no-support") opt.support = false;
        else if (arg == "--stream") opt.stream = true;
        else if (arg == "--match-phase") opt.match_phase = true;
        else if (arg == "--parity-core") opt.parity_core = true;
        else if (arg.rfind("--after=",0) == 0) {
            opt.after = integer(arg.substr(8));
            if (opt.after < 0) throw std::invalid_argument("negative conflict budget");
        }
        else if (arg == "--guide") opt.guide = true;
        else if (arg == "--lrat") opt.lrat = true;
        else if (arg == "--phase") opt.phase = true;
        else if (arg == "--no-graph") opt.graph = false;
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
    if (order && width<0) throw std::invalid_argument("--order requires --width");
    if (!file) throw std::invalid_argument("input required, see --help");
    if (opt.after > 0 && opt.guide) throw std::invalid_argument("live guide needs eager observation");
    if (opt.match_phase && (opt.guide || opt.after == 0))
        throw std::invalid_argument("matching phases need a CDCL warmup");
    if (opt.parity_core && !opt.graph) throw std::invalid_argument("parity core needs graph recognition");
    if (opt.stream && (opt.guide || opt.match_phase || opt.parity_core || opt.after >= 0))
        throw std::invalid_argument("streaming bypasses structural options");
    if ((front || opt.resume_only) && (opt.after>=0 || opt.guide || opt.phase || opt.match_phase ||
            opt.stream || (front && opt.resume_only)))
        throw std::invalid_argument("conflicting frontend or CDCL options");
    using Clock = std::chrono::steady_clock;
    const auto start = Clock::now();
    Dimacs input(file);
    File proof(path ? std::fopen(path, "wbx") : nullptr, std::fclose);
    if (path && !proof) throw std::runtime_error("proof file must be new and writable");
    Stats s;
    if (front && opt.lrat) s.completion_target=proof.get();
    Model m;
    if (front && width<0) completion_signal(input,opt,file);
    bool support = width<0 && !opt.resume_only && support_refutation(file,input.vars,input.clauses,proof.get(),opt,s);
    int status = 20;
    if (!support) {
        if (width>=0) {
            status=0;
            if (!input.large && input.vars<=50000 && input.clauses<=200000) {
                Arena arena;
                arena.read(input);
                status=width_solve(arena.unpack(input.vars),width,order,m,s,proof.get(),opt.lrat);
            }
        } else if (front) status = frontend(input,opt,m,s,proof.get());
#ifndef ATLAS_FRONT_ONLY
        else status = search(input,opt,m,s,proof.get(),path);
#endif
    }
    if (proof) {
        bool failed = std::ferror(proof.get());
        if (std::fclose(proof.release()) || failed) throw std::runtime_error("proof write failed");
    }
    const auto solved = Clock::now();
    if (status == 10 && !input.accepts(m)) throw std::logic_error("model failed original formula");
    const auto checked = Clock::now();
    auto micros = [](auto dt) { return std::chrono::duration_cast<std::chrono::microseconds>(dt).count(); };
    std::cout << "c path " << (width>=0 ? (status?"elimination":"width-limit") : support ? "support" : s.empty ? "empty" :
              s.rank_fold>1 ? "fold-hall" : s.rank_leaves ? "branch-hall" : s.prefix ? "prefix-hall" : s.distinct ? "window-model" : s.patterns ? "packing" : s.payments ? "transport-hall" : s.separators ? "separator" : s.reset_tries ? "synchronization" : s.horizon ? "planning" : s.or_pairs ? "or-parity" :
              s.recovered && s.components ? "implied-component" : s.recovered && s.clique ? "implied-clique" :
              s.recovered && s.field ? "implied-field" : s.odd ? "tutte" : s.closure && s.modulus ? "implied-modular" : s.closure ? "implied-hall" :
              s.windows ? "window-hall" : s.divisor ? "threshold" : s.modulus ? "modular" :
              s.restored ? "restored-hall" : s.omission ? "omission-hall" : s.activated ? "activation-hall" : s.bit_width ? "binary-hall" : s.components ? "component-hall" : s.twins ? "twin-hall" : s.bounds ? "counter-hall" :
              s.clique ? "clique-hall" : s.capacity ? "capacity" : s.lifted ? "colour-hall" :
              s.layers ? "cover" : s.mixed ? "mixed" : s.field==2 && s.blocks ? "field2" : s.field>3 ? "prime" : s.field==3 ? "field3" : s.field==2 ? (s.partial ? "shortened" : "xor") : s.graph ? "graph" :
              s.affine ? "affine" : s.hall ? "hall" : s.order ? "order" : s.factored ? "factored" : front ? "miss" : "cdcl")
              << " rank_fold " << s.rank_fold << " rank_leaves " << s.rank_leaves << " rank_roles " << s.rank_roles
              << " join_steps " << s.join_steps
              << " layout_us " << s.layout_us << " cover_us " << s.cover_us
              << " payments " << s.payments << " distinct " << s.distinct << " transport_bound " << s.transport_bound
              << " patterns " << s.patterns << " separators " << s.separators << " horizon " << s.horizon << " wires " << s.wires << " reset_tries " << s.reset_tries
              << " forward_states " << s.forward_states << " backward_states " << s.backward_states
              << " windows " << s.windows << " anchors " << s.anchors << " divisor " << s.divisor
              << " modulus " << s.modulus << " twins " << s.twins << " bounds " << s.bounds
              << " induced " << s.induced << " cells " << s.cells
              << " restored " << s.restored << " omission " << s.omission << " activated " << s.activated << " clique " << s.clique << " capacity " << s.capacity << " lifted " << s.lifted
              << " layers " << s.layers << " mixed " << s.mixed << " nodes " << s.nodes
              << " field " << s.field << " partial " << s.partial << " or_pairs " << s.or_pairs << " or_steps " << s.or_steps
              << " wide " << s.wide << " blocks " << s.blocks << " rank " << s.rank
              << " order " << s.order << " incidence " << s.incidence
              << " components " << s.components << " sparse_cells " << s.sparse_cells
              << " closure " << s.closure << " implied " << s.implied << " longest " << s.longest
              << " normalized " << s.normalized << " aliases " << s.aliases << " barrier " << s.barrier
              << " recovered " << s.recovered << " auxiliary " << s.auxiliary
              << " odd " << s.odd << " parity_steps " << s.parity_steps
              << " bit_width " << s.bit_width << " differences " << s.differences
              << " decoder " << s.decoder << " mutexes " << s.mutexes << " bit_fresh " << s.bit_fresh
              << " stream " << s.streaming << " warmup " << s.warmup << " scans " << s.scans
              << " residual " << s.residual << " match_hints " << s.match_hints
              << " load_us " << s.load_us << " solve_us " << micros(solved-start)
              << " verify_us " << micros(checked-solved)
              << " screen_us " << s.screen_us << " support_rows " << s.support
              << " projected " << s.projected << " gates " << s.gates << " split_steps " << s.split_steps
              << " equations " << s.graph << " flips " << s.flips << " phases " << s.phases
              << " core_rows " << s.core_rows << " copies " << s.copies << " copy_steps " << s.copy_steps
              << " parity " << s.parity << " inputs " << s.inputs << " forms " << s.forms
              << " hypotheses " << s.hypotheses << " completions " << s.completions
              << " groups " << s.groups << " columns " << s.columns << " hall " << s.hall
              << " proof_steps " << s.proof_steps << " guided " << s.guided
              << " conflicts " << s.conflicts << " decisions " << s.decisions << '\n';
    std::cout << "s " << (status == 10 ? "SATISFIABLE" : status == 20 ? "UNSATISFIABLE" : "UNKNOWN") << '\n';
    if (status == 10) {
        std::cout << 'v';
        for (int i = 1; i <= input.vars; ++i) {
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
