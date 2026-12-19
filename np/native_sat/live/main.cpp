// Experimental opt-in IPASIR-UP driver. Proof consumers must check the
// resulting text LRAT against the original CNF, including on early exits.
#include "lift.hpp"
#include "../stream.hpp"
#include "cadical.hpp"
#include "tracer.hpp"
#include <iostream>
#include <set>

namespace atlas::live {
struct Config {
    std::string mode="active";
    Row milestones{10000,50000,200000}, prefer;
    bool verbose=false, wide=false, screen=false;
    int depth=4, budget_us=20000, stop=0;
};

// Enforce that a proposed clause is derived before it is used. CaDiCaL
// treats external clauses as originals, so its LRAT stream alone would
// leave an unchecked axiom. We assign independent proof labels instead.
struct Bridge : CaDiCaL::Tracer, CaDiCaL::ExternalPropagator {
    CaDiCaL::Solver &solver;
    Config cfg;
    int n,m;
    Emit out;
    Database db;
    Row trail, decisions, queue;
    std::vector<std::pair<size_t,size_t>> levels;
    std::vector<Step> pending;
    int next_var;
    int64_t live_literals=0;
    size_t cursor=0, milestone=0;
    int last_depth=-1, scans=0, hits=0, expired=0, learned=0;
    int64_t micros=0;
    bool closed=false, retry=false;
    std::set<Row> seen;
    Bridge(CaDiCaL::Solver &s,Config c,int vars,int clauses,FILE *f)
        : solver(s),cfg(c),n(vars),m(clauses),out{f,true,m,n,{}},next_var(n) {}

    void remember(int64_t id,int label,const Row &c,bool derived) {
        for (int l:c) if (std::abs(l)>n) throw std::logic_error("unexpected CDCL extension");
        live_literals+=c.size();
        if (!db.emplace(id,Premise{label,c,derived,id>m}).second)
            throw std::logic_error("duplicate active clause");
        if (db.size()>(cfg.wide?3500000u:500000u) || live_literals>(cfg.wide?25000000:12000000)
            || out.id>(cfg.wide?8000000:2000000)) throw std::runtime_error("live prototype cap");
    }
    void add_original_clause(int64_t id,bool,const Row &c,bool restored) override {
        if (restored) throw std::logic_error("restoration unsupported");
        if (id<=m) { remember(id,int(id),c,false); return; }
        if (pending.empty() || pending.back().clause!=c || c!=queue)
            throw std::logic_error("uncertified external axiom");
        for (const Step &s:pending) out.add(s.clause,s.hints);
        remember(id,out.id,c,true);
        closed=c.empty();
        retry=c.size()==1;
        ++hits;
        pending.clear();
        queue.clear();
        cursor=0;
    }
    void add_derived_clause(int64_t id,bool redundant,int witness,const Row &c,
                            const std::vector<int64_t> &antecedents) override {
        if (witness) throw std::logic_error("CDCL RAT unsupported");
        Row hints;
        for (int64_t a:antecedents) {
            if (a<=0) throw std::logic_error("unexpected CDCL RAT target");
            hints.push_back(db.at(a).label);
        }
        if (!closed) {
            int label=out.add(c,hints);
            remember(id,label,c,redundant);
            if (c.size()<=2) ++learned;
            closed=c.empty();
        }
    }
    void delete_clause(int64_t id,bool,const Row &) override {
        // Remove the premise from future snapshots. Earlier proof clauses
        // may remain in the checker because CDCL additions are RUP and all
        // RAT pivots in the structural compilers use fresh variable ranges.
        auto it=db.find(id);
        if (it!=db.end()) {
            live_literals-=it->second.clause.size();
            db.erase(it);
        }
    }
    void notify_assignment(const Row &lits) override {
        for (int l:lits) {
            trail.push_back(l);
            // CaDiCaL 3.1.0 looks up the external *index* here. Keep
            // the signed trail literal as the guard, including negatives.
            if (!levels.empty() && solver.is_decision(std::abs(l))) decisions.push_back(l);
        }
    }
    void notify_new_decision_level() override { levels.emplace_back(trail.size(),decisions.size()); }
    void notify_backtrack(size_t level) override {
        while (levels.size()>level) {
            trail.resize(levels.back().first);
            decisions.resize(levels.back().second);
            levels.pop_back();
        }
    }
    bool cb_check_found_model(const Row &) override { return true; }
    int cb_decide() override {
        for (int x:cfg.prefer)
            if (std::none_of(trail.begin(),trail.end(),[&](int v){return std::abs(v)==std::abs(x);}))
                return x;
        return 0;
    }
    // Resolve only the structural suffix. Report the exact frontier of
    // CDCL premises cited by the final clause, excluding staged dead ends.
    void support(const Attempt &a) const {
        std::set<int> used{a.base+int(a.steps.size())};
        for (int j=int(a.steps.size());j;--j) if (used.erase(a.base+j))
            for (int h:a.steps[j-1].hints) used.insert(std::abs(h));
        int originals=0, derived=0, short_count=0;
        for (const auto &[id,p]:db) if (used.erase(p.label)) {
            if (!p.derived) { ++originals; continue; }
            ++derived;
            if (p.clause.size()>2) continue;
            ++short_count;
            std::cout<<"c cited "<<id<<" label "<<p.label<<" redundant "<<p.redundant<<" clause";
            for (int l:p.clause) std::cout<<" "<<l;
            std::cout<<" 0\n";
        }
        if (!used.empty()) throw std::logic_error("unmapped structural dependency");
        std::cout<<"c support original "<<originals<<" derived "<<derived<<" short "<<short_count<<"\n";
    }

    bool probe(int depth,int64_t conflicts) {
        Row g(decisions.begin(),decisions.begin()+depth);
        if (!g.empty() && !seen.insert(g).second) return false;
        ++scans;
        if (cfg.verbose) {
            std::cout<<"c probe "<<conflicts<<" decisions";
            for (int l:g) std::cout<<" "<<l;
            std::cout<<" 0 live "<<db.size()<<"\n"<<std::flush;
        }
        if (cfg.mode=="observer") return false;
        auto start=Clock::now();
        Attempt a(n,out.id,next_var,g,start+std::chrono::microseconds(cfg.budget_us));
        if (cfg.wide) a.limit=250000;
        bool ok=false, capped=false;
        try {
            ok=a.search(db);
            a.budget();
        } catch (const Attempt::Budget &) { ++expired; ok=false; capped=true; }
        auto elapsed=std::chrono::duration_cast<std::chrono::microseconds>(Clock::now()-start).count();
        micros+=elapsed;
        if (cfg.verbose)
            std::cout<<"c scan "<<(ok?"hit":capped?"cap":"miss")<<" us "<<elapsed
                     <<" slices "<<a.slices<<" selected "<<a.selected
                     <<" units "<<a.units<<" binaries "<<a.binaries<<"\n"<<std::flush;
        if (!ok) return false;
        for (int l:g) queue.push_back(-l);
        if (a.steps.empty() || a.steps.back().clause!=queue)
            throw std::logic_error("failed discharge");
        std::cout<<"c hook "<<a.kind<<" conflicts "<<conflicts<<" depth "<<depth
                 <<" units "<<a.units<<" binaries "<<a.binaries
                 <<" steps "<<a.steps.size()<<" guard";
        for (int l:g) std::cout<<" "<<l;
        std::cout<<" 0\n";
        if (cfg.verbose) support(a);
        pending=std::move(a.steps);
        next_var=a.fresh;
        return true;
    }
    bool cb_has_external_clause(bool &forgettable) override {
        forgettable=false;
        if (closed) return false;
        if (!pending.empty()) return true;
        int64_t conflicts=solver.get_statistic_value("conflicts");
        if (retry) {
            retry=false;
            if (probe(0,conflicts)) return true;
        }
        if (milestone<cfg.milestones.size() && conflicts>=cfg.milestones[milestone]) {
            ++milestone;
            last_depth=0;
            if (probe(0,conflicts)) return true;
        }
        if (!milestone || last_depth>=cfg.depth) return false;
        while (last_depth<cfg.depth && last_depth<int(decisions.size()))
            if (probe(++last_depth,conflicts)) return true;
        return false;
    }
    int cb_add_external_clause_lit() override {
        return cursor<queue.size()?queue[cursor++]:0;
    }
};

int run(const char *src,const char *dst,Config cfg) {
    Dimacs input(src);
    if (input.large || input.vars>(cfg.wide?1000000:30000) || input.clauses>(cfg.wide?2500000:250000))
        throw std::runtime_error("input exceeds prototype bounds");
    for (int l:cfg.prefer) if (!l || l>input.vars || l< -input.vars || !cfg.depth)
        throw std::invalid_argument("invalid preferred decision");
    File file(std::fopen(dst,"wbx"),std::fclose);
    if (!file) throw std::runtime_error("fresh proof path required");
    CaDiCaL::Solver s;
    // The pinned solver owns attached proof tracers, including on exceptions.
    auto observer=std::make_unique<Bridge>(s,cfg,input.vars,input.clauses,file.get());
    Bridge &b=*observer;
    s.set("quiet",1);
    s.set("factor",0);
    s.set("lrat",1);
    s.connect_proof_tracer(observer.release(),true);
    s.resize(input.vars);
    s.reserve_input_ids(input.clauses);
    Formula p{input.vars,{}};
    Row row;
    input.read([&](int l){
        s.add(l);
        if (l) {
            if (row.size()>=100000) throw std::runtime_error("row cap");
            row.push_back(l);
        }
        else { p.rows.push_back(std::move(row)); row.clear(); }
    });
    bool attach=cfg.mode!="plain";
    Row watch;
    if (attach && cfg.screen) {
        auto start=Clock::now();
        Candidates c(p);
        attach=c.count>0;
        watch=std::move(c.marked);
        for (int x:cfg.prefer) if (!watch[std::abs(x)])
            throw std::invalid_argument("preferred decision outside observed subset");
        auto us=std::chrono::duration_cast<std::chrono::microseconds>(Clock::now()-start).count();
        std::cout<<"c screen candidates "<<c.count<<" uniform "<<c.uniform<<" irregular "<<c.irregular
                 <<" tables "<<c.tables<<" us "<<us<<"\n";
    }
    int observed=0;
    if (attach) {
        s.connect_external_propagator(&b);
        if (cfg.depth) for (int i=1;i<=input.vars;++i)
            if (watch.empty() || watch[i]) { s.add_observed_var(i); ++observed; }
    }
    if (cfg.verbose) std::cout<<"c attach "<<attach<<" observed "<<observed<<"\n"<<std::flush;
    if (cfg.stop) s.limit("conflicts",cfg.stop);
    int status=s.solve();
    if (status==10) {
        Model model(input.vars+1);
        for (int i=1;i<=input.vars;++i) model[i]=s.val(i)>0?1:-1;
        if (!p.accepts(model)) throw std::logic_error("invalid CDCL model");
        std::cout<<"v";
        for (int i=1;i<=input.vars;++i) std::cout<<" "<<(model[i]>0?i:-i);
        std::cout<<" 0\n";
    }
    if (status==20 && !b.closed) {
        auto it=std::find_if(b.db.begin(),b.db.end(),[](const auto &e){return e.second.clause.empty();});
        if (it==b.db.end()) throw std::logic_error("no empty clause");
        b.out.add({},{it->second.label});
    }
    b.out.flush();
    if (std::fflush(file.get())) throw std::runtime_error("proof write failed");
    std::cout<<"c mode "<<cfg.mode<<" probes "<<b.scans<<" hits "<<b.hits<<" expired "<<b.expired
             <<" scan_us "<<b.micros<<" learned "<<b.learned
             <<" conflicts "<<s.get_statistic_value("conflicts")
             <<" decisions "<<s.get_statistic_value("decisions")<<"\n";
    if (attach) s.disconnect_external_propagator();
    std::cout<<"s "<<(status==20?"UNSATISFIABLE":status==10?"SATISFIABLE":"UNKNOWN")<<"\n";
    return status;
}
} // namespace atlas::live

int main(int argc,char **argv) try {
    using namespace atlas::live;
    Config cfg;
    if (argc<3) throw std::invalid_argument("atlas-live [options] input.cnf proof.lrat");
    for (int i=1;i<argc-2;++i) {
        std::string arg=argv[i];
        if (arg=="--verbose") cfg.verbose=true;
        else if (arg=="--wide") cfg.wide=true;
        else if (arg=="--screen") cfg.screen=true;
        else if (arg=="--plain") cfg.mode="plain";
        else if (arg=="--observer") cfg.mode="observer";
        else if (arg.rfind("--prefer=",0)==0) cfg.prefer.push_back(std::stoi(arg.substr(9)));
        else if (arg.rfind("--depth=",0)==0) cfg.depth=std::stoi(arg.substr(8));
        else if (arg.rfind("--first=",0)==0) cfg.milestones={std::stoi(arg.substr(8))};
        else if (arg.rfind("--cap-us=",0)==0) cfg.budget_us=std::stoi(arg.substr(9));
        else if (arg.rfind("--stop=",0)==0) cfg.stop=std::stoi(arg.substr(7));
        else throw std::invalid_argument(arg);
    }
    if (cfg.depth<0 || cfg.depth>8 || cfg.budget_us<=0 || cfg.milestones.front()<0 || cfg.stop<0)
        throw std::invalid_argument("invalid probe bounds");
    return run(argv[argc-2],argv[argc-1],cfg);
} catch (const std::exception &e) {
    std::cerr<<"atlas-live: "<<e.what()<<"\n";
    return 1;
}
