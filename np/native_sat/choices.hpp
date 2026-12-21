#pragma once
#include "domains.hpp"
#include <map>

namespace atlas::choices {
// Keep original IDs and all incidences, including shared alternatives.
// Binary EO rows have a sign ambiguity. Choose one orientation per pair.
struct Cells {
    const Formula &p;
    Rows owners;
    Row ids;
    Cells(const Formula &p,Row choices):p(p),owners(2*p.vars+2),ids(std::move(choices)) {
        for (int id:ids) for (int x:row(id)) owners[slot(x)].push_back(id);
    }
    explicit Cells(const Formula &p):p(p),owners(2*p.vars+2) {
        std::unordered_set<uint64_t> pairs;
        for (const auto &r:p.rows) if (r.size()==2)
            for (int i:{0,1}) pairs.insert(Domains::key(-r[i],-r[1-i]));
        for (int id=1;id<=int(p.rows.size());++id) {
            const Row &r=row(id);
            if (r.size()<2 || r.size()>11) continue;
            bool eo=true;
            for (size_t i=0;i<r.size() && eo;++i) for (size_t j=0;j<i;++j)
                if (std::abs(r[i])==std::abs(r[j]) ||
                    !pairs.count(Domains::key(r[i],r[j]))) eo=false;
            if (!eo || (r.size()==2 && !owners[slot(-r.front())].empty())) continue;
            ids.push_back(id);
            for (int g:r) owners[slot(g)].push_back(id);
        }
    }
    const Row &row(int id) const { return p.rows[id-1]; }
};

struct Limit {};
struct Trace {
    const Formula &source;
    int vars, offset, budget=2000000;
    struct Step { Row clause,hints; };
    std::vector<Step> steps;
    explicit Trace(const Formula &p):source(p),vars(p.vars),offset(int(p.rows.size())) {}
    int add(Row clause,Row hints={}) {
        budget-=int(1+clause.size()+hints.size());
        if (budget<0 || steps.size()>=120000) throw Limit{};
        steps.push_back({std::move(clause),std::move(hints)});
        return offset+int(steps.size());
    }
    // A selector for a nonempty disjunction. The one opposite pivot
    // occurrence makes each reverse RAT resolvent a tautology.
    int disjunction(const Row &xs,Row &reverse) {
        int v=++vars;
        Row def{-v};
        def.insert(def.end(),xs.begin(),xs.end());
        int id=add(std::move(def));
        for (int x:xs) reverse.push_back(add({v,-x},{-id}));
        return v;
    }
    // Check the unit-hint order before publishing, including on cyclic,
    // overlapping or degenerate input. RAT steps are only fresh definitions.
    bool replay() const {
        Model a(vars+1);
        Row touched;
        int last=offset;
        for (const auto &step:steps) {
            ++last;
            if (step.hints.empty() || step.hints.front()<0) continue;
            for (int l:step.clause) {
                if (a[std::abs(l)]) return false;
                a[std::abs(l)]=l>0?-1:1;
                touched.push_back(std::abs(l));
            }
            bool conflict=false;
            for (int id:step.hints) {
                if (conflict || id<=0 || id>=last) return false;
                const Row &cl=id<=offset?source.rows[id-1]:steps[id-offset-1].clause;
                int unit=0;
                for (int l:cl) {
                    int s=a[std::abs(l)];
                    if (!s) {
                        if (unit) return false;
                        unit=l;
                    } else if ((s>0)==(l>0)) return false;
                }
                if (!unit) conflict=true;
                else {
                    a[std::abs(unit)]=unit>0?1:-1;
                    touched.push_back(std::abs(unit));
                }
            }
            if (!conflict) return false;
            for (int v:touched) a[v]=0;
            touched.clear();
        }
        return true;
    }
    void write(FILE *file,bool lrat) const {
        int id=offset;
        if (file) for (const auto &s:steps) {
            if (lrat) std::fprintf(file,"%d ",++id);
            for (int x:s.clause) std::fprintf(file,"%d ",x);
            if (lrat) {
                std::fputs("0 ",file);
                for (int x:s.hints) std::fprintf(file,"%d ",x);
            }
            std::fputs("0\n",file);
        }
    }
    bool finish(FILE *file,bool lrat,Stats &st) const {
        if (steps.empty() || !steps.back().clause.empty() || !replay()) return false;
        st.proof_ready(file);
        write(file,lrat);
        st.proof_steps=int(steps.size());
        return true;
    }
};

bool propagate(const Cells &,Stats &,FILE *,bool);
} // namespace atlas::choices
