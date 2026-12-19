#pragma once
#include "../components.hpp"
#include "../input.hpp"
#include <chrono>
#include <map>
#include <string>

namespace atlas::live {
using Clock = std::chrono::steady_clock;
struct Premise { int label; Row clause; bool redundant, derived; };
using Database = std::map<int64_t,Premise>;
struct Step { Row clause, hints; };

// One speculative certificate transaction. Its last line must be exactly
// the clause returned to IPASIR-UP. No output or solver changes on a miss.
struct Attempt {
    const int n, base;
    int fresh;
    const Row guard; // decisions, with trail polarity
    const Clock::time_point deadline;
    std::vector<Step> steps;
    std::string kind;
    int units=0, binaries=0;
    static constexpr int limit=50000;
    struct Budget {};

    Attempt(int vars,int last,int high,Row g,Clock::time_point until)
        : n(vars),base(last),fresh(high),guard(std::move(g)),deadline(until) {}
    void budget() const {
        if (Clock::now()>=deadline || steps.size()>=limit) throw Budget{};
    }
    int add(Row clause,Row hints) {
        if ((steps.size()&127)==0 || steps.size()>=limit) budget();
        for (int l:guard) clause.push_back(-l);
        steps.push_back({std::move(clause),std::move(hints)});
        return base+int(steps.size());
    }

    // Local compilers number their inputs 1..m. Relocate every addition,
    // map signed LRAT targets and reserve fresh extension variables globally.
    void read_proof(FILE *f,Row labels) {
        if (std::fflush(f) || std::fseek(f,0,SEEK_SET))
            throw std::runtime_error("cannot rewind local certificate");
        int shift=fresh-n, id=0;
        bool closed=false;
        while (std::fscanf(f,"%d",&id)==1) {
            // Parity contraction can discard old gate IDs. The outer
            // proof retains them. Later RAT pivots are always fresh.
            char token=0;
            if (std::fscanf(f," %c",&token)!=1) throw std::logic_error("missing record");
            if (token=='d') {
                int old=0;
                do {
                    if (std::fscanf(f,"%d",&old)!=1) throw std::logic_error("bad deletion");
                } while (old);
                continue;
            }
            std::ungetc(token,f);
            if (closed || id!=int(labels.size())) throw std::logic_error("nonlinear proof IDs");
            Row c,h;
            for (Row *part:{&c,&h}) for (;;) {
                int a=0;
                if (std::fscanf(f,"%d",&a)!=1) throw std::logic_error("incomplete local proof");
                if (!a) break;
                int v=std::abs(a);
                if (part==&h) v=labels.at(v);
                else if (v>n) { v+=shift; fresh=std::max(fresh,v); }
                part->push_back(a>0?v:-v);
            }
            closed=c.empty();
            labels.push_back(add(std::move(c),std::move(h)));
        }
        if (!closed || std::ferror(f)) throw std::logic_error("missing local contradiction");
    }

    bool compile(const Formula &p,const Row &labels) {
        if (p.rows.empty()) return false;
        budget();
        Stats st;
        Options opt;
        opt.lrat=opt.parity_core=true;
        // Discover before opening a file. The same deterministic routine
        // regenerates the witness on a hit only.
        auto run=[&](FILE *f) {
            if (kind.empty() || kind=="component") {
                if (component_hall(p,st,f,true)) { kind="component"; return true; }
                budget();
            }
            if (kind.empty() || kind=="clique") {
                if (clique_hall(p,st,f,true)) { kind="clique"; return true; }
                budget();
            }
            if (kind.empty() || kind=="parity") {
                if (parity_refutation(p,f,opt,st,[]{})) { kind="parity"; return true; }
            }
            return false;
        };
        if (!run(nullptr)) return false;
        budget();
        if (st.sparse_cells>limit/3 || st.clique>25 || st.graph>512) throw Budget{};
        File file(std::tmpfile(),std::fclose);
        if (!file) throw std::runtime_error("cannot create temporary proof");
        st=Stats{};
        if (!run(file.get())) throw std::logic_error("lost structural witness");
        read_proof(file.get(),labels);
        budget();
        return true;
    }

    bool search(const Database &db) {
        if (db.size()>500000 || n>30000) return false;
        Model val(n+1);
        for (int l:guard) val[std::abs(l)]=l>0?1:-1;
        Formula raw{n,{}};
        Row ids{0};
        size_t volume=0;
        for (const auto &[id,p]:db) {
            if ((++volume&1023)==0) budget();
            if (p.redundant && p.clause.size()>2) continue;
            if (p.clause.size()>512) continue;
            Row c;
            bool hit=false;
            for (int x:p.clause) {
                int v=val[std::abs(x)];
                if (!v) c.push_back(x);
                else if (v==(x>0?1:-1)) { hit=true; break; }
            }
            if (hit) continue;
            if (c.empty()) { kind="propagation"; add({}, {p.label}); return true; }
            if (p.derived) { units+=p.clause.size()==1; binaries+=p.clause.size()==2; }
            raw.rows.push_back(std::move(c));
            ids.push_back(p.label);
        }
        // Under the negated guard, each residual premise is exactly the
        // original live clause. In particular retain singleton demands.
        if (compile(raw,ids)) return true;
        Row reason(n+1);
        bool assigned=false;
        for (int pass=0;pass<6;++pass) {
            budget();
            bool change=false;
            for (size_t i=0;i<raw.rows.size();++i) {
                int unit=0;
                bool skip=false;
                for (int x:raw.rows[i]) {
                    int v=val[std::abs(x)];
                    if (v ? v==(x>0?1:-1) : unit!=0) { skip=true; break; }
                    if (!v) unit=x;
                }
                if (skip) continue;
                Row hints;
                for (int x:raw.rows[i]) if (x!=unit) hints.push_back(reason[std::abs(x)]);
                hints.push_back(ids[i+1]);
                if (!unit) { kind="propagation"; add({},std::move(hints)); return true; }
                val[std::abs(unit)]=unit>0?1:-1;
                reason[std::abs(unit)]=hints.size()==1 ? ids[i+1] : add({unit},std::move(hints));
                assigned=change=true;
            }
            if (!change) break;
        }
        if (!assigned) return false;
        Formula reduced{n,{}};
        Row remap{0};
        for (size_t i=0;i<raw.rows.size();++i) {
            Row c,h;
            bool hit=false;
            for (int x:raw.rows[i]) {
                int v=val[std::abs(x)];
                if (!v) c.push_back(x);
                else if (v==(x>0?1:-1)) { hit=true; break; }
                else h.push_back(reason[std::abs(x)]);
            }
            if (hit) continue;
            int id=ids[i+1];
            if (!h.empty()) {
                h.push_back(id);
                id=add(c,std::move(h));
            }
            if (c.empty()) { kind="propagation"; return true; }
            remap.push_back(id);
            reduced.rows.push_back(std::move(c));
        }
        return compile(reduced,remap);
    }
};
} // namespace atlas::live
