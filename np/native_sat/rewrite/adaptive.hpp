// Optional adaptive policy. Heuristic evidence may propose a permutation,
// but only Search::check can authorize moving an original clause.
struct Slice {
    Search &s;
    Row owner, mate;
    int64_t fuel=2500000;
    using Tag=std::pair<int,U>;
    using Pattern=std::pair<bool,std::vector<Tag>>;
    using Candidates=std::map<Pattern,Row>;

    explicit Slice(Search &s):s(s),owner(s.t.n+1),mate(s.t.n+1) {}

    // Ownership is an alignment hint for distinct values of one cell.
    // Unknown or ambiguous ownership is safe: the final test is exact.
    Candidates around(int x) {
        Candidates seen;
        for (int id:s.incident[std::abs(x)]) {
            const auto &r=s.t.db[id];
            fuel-=int64_t(r.size());
            if (fuel<=0) break;
            if (r.size()>64) continue;
            Pattern key;
            std::vector<std::pair<Tag,int>> rest;
            for (int l:r) {
                if (std::abs(l)==std::abs(x)) key.first=l==x;
                else rest.push_back({{owner[std::abs(l)],s.colour[slot(l)]},l});
            }
            std::sort(rest.begin(),rest.end());
            bool unique=true;
            Row values;
            for (auto &[tag,v]:rest) {
                if (!values.empty() && tag==key.second.back()) { unique=false; break; }
                key.second.push_back(tag);
                values.push_back(v);
            }
            if (!unique) continue;
            auto [it,inserted]=seen.emplace(std::move(key),std::move(values));
            if (!inserted) it->second.clear();
        }
        return seen;
    }

    // Propagate only forced matches between incident clauses. The queue
    // stores oriented pairs, so a sign-flipped palette needs no special case.
    bool propagate(int x,int y,Row &a,Row &b) {
        auto bind=[&](int u,int v) {
            if (u==v) return true;
            if (std::abs(u)==std::abs(v)) return false;
            int p=u>0?v:-v, q=v>0?u:-u;
            int &m=mate[std::abs(u)], &n=mate[std::abs(v)];
            if (m || n) return m==p && n==q;
            m=p; n=q; a.push_back(u); b.push_back(v);
            return true;
        };
        bool ok=bind(x,y);
        for (size_t i=0;ok && i<a.size();++i) {
            auto left=around(a[i]), right=around(b[i]);
            if (fuel<=0 || a.size()>4096) { ok=false; break; }
            for (const auto &[pattern,row]:left) {
                auto it=right.find(pattern);
                if (it==right.end() || it->second.size()!=row.size()) continue;
                for (size_t j=0;j<row.size();++j)
                    if (!bind(row[j],it->second[j])) { ok=false; break; }
                if (!ok) break;
            }
        }
        for (const Row *r:{&a,&b}) for (int l:*r) mate[std::abs(l)]=0;
        Action action;
        return ok && a.size()>=2 && a.size()<=4096 && s.check(a,b,action);
    }

    Rows discover() {
        Row seeds;
        for (int id=1;id<=s.t.m;++id) {
            const auto &r=s.t.db[id];
            if (r.size()<3 || r.size()>64) continue;
            U h=s.colour[slot(r.front())];
            if (!std::all_of(r.begin(),r.end(),[&](int l){return s.colour[slot(l)]==h;})) continue;
            seeds.push_back(id);
            for (int l:r) {
                int &v=owner[std::abs(l)];
                v=v ? -1 : id;
            }
        }
        auto degree=[&](int i){return s.incident[std::abs(s.t.db[i].front())].size();};
        std::stable_sort(seeds.begin(),seeds.end(),[&](int i,int j){return degree(i)>degree(j);});
        Rows best;
        int tried=0;
        for (int id:seeds) {
            if (fuel<=0 || s.fuel<=0 || tried++>=32) break;
            Rows group;
            const auto &seed=s.t.db[id];
            for (size_t j=1;j<seed.size() && fuel>0;++j) {
                Row a,b;
                if (!propagate(seed[0],seed[j],a,b)) continue;
                if (group.empty()) group.push_back(a);
                if (a!=group[0]) continue;
                bool overlap=false;
                // Don't change signatures during propagation of later pairs.
                for (const auto &other:group) for (int l:other) mate[std::abs(l)]=1;
                for (int l:b) overlap |= mate[std::abs(l)]!=0;
                for (const auto &other:group) for (int l:other) mate[std::abs(l)]=0;
                if (!overlap) group.push_back(std::move(b));
            }
            if (group.size()>=3 && group.size()*group[0].size()>
                (best.empty()?0:best.size()*best[0].size())) best=std::move(group);
            if (!best.empty() && best.size()==seed.size()) break;
        }
        return best;
    }
};

struct Ranking {
    int width=0, guard=0, runner=0, multiplicity=0;
};

// One-step BCP on either sign, restricted to other coordinates in block 0.
// Exact permutations transport those counts to every block.
Ranking rank(Search &s,Rows &group) {
    const auto &a=group.front();
    int r=int(a.size());
    Row member(s.t.n+1,-1), order(r), power(r), density(r), mult(r);
    std::map<U,int> freq;
    // Orientations introduced by a traversal must not create spurious
    // singleton colours on an otherwise homogeneous palette.
    auto colour=[&](int x){return std::min(s.colour[slot(x)],s.colour[slot(-x)]);};
    for (int x:a) ++freq[colour(x)];
    for (size_t i=0;i<group.size();++i) for (int x:group[i]) member[std::abs(x)]=int(i);
    std::iota(order.begin(),order.end(),0);
    for (int i=0;i<r;++i) {
        int x=a[i], v=std::abs(x);
        mult[i]=freq[colour(x)];
        Row fans[2];
        for (int id:s.incident[v]) {
            const auto &c=s.t.db[id];
            if (c.size()==2) {
                int j=std::abs(c[0])==v ? 0 : 1, w=std::abs(c[1-j]);
                if (!member[w]) fans[c[j]==x].push_back(w);
            }
            if (std::any_of(c.begin(),c.end(),[&](int l){return member[std::abs(l)]>0;}))
                density[i]+=c.size()==2 ? 4 : 1;
        }
        for (auto &row:fans) {
            std::sort(row.begin(),row.end());
            power[i]+=int(std::unique(row.begin(),row.end())-row.begin());
        }
    }
    auto score=[&](int i){return std::make_tuple(power[i],-mult[i],density[i]);};
    std::stable_sort(order.begin(),order.end(),[&](int i,int j){return score(i)>score(j);});
    int first=order.front(), next=order[1];
    bool narrow=mult[first]==1 && power[first]>=2 && (power[first]>power[next] || mult[next]>1);
    for (auto &block:group) {
        Row sorted;
        for (int i:order) sorted.push_back(block[i]);
        block.swap(sorted);
    }
    return {narrow ? 1 : r,power[first],power[next],mult[first]};
}

struct Budget {
    int moves, additions, fresh;
};

Budget counts(int k,int r,int w,int p,int touched) {
    int n=p*k-p*(p+1)/2;
    int decreases=n-p, bounds=n-(k-1), paths=2*n-3*p+(p==k-1);
    return {n, n*(8*r+16*w-11)+decreases*(9*w-7)+bounds*(10*w-8)
               +paths*(6*w-5)+2*touched,
            n*(2*r+w)+(w-1)*(n+decreases+bounds+paths)};
}
