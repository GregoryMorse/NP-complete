// Bounded paired individualization/refinement. Search for signed block
// transpositions only. Colours may collide and rounds can stop early.
// Search::check is the authority on the original clauses.
struct Individualize {
    Search &s;
    int64_t fuel=10000000;
    int nodes=0;
    using Key=std::array<U,4>;

    void refine(Colours &h) {
        Colours next(h.size());
        for (size_t j=2;j<h.size();++j) next[j]=mix(h[j]+3*mix(h[j^1]+1));
        for (int i=1;i<=s.t.m;++i) {
            const auto &r=s.t.db[i];
            U signature=r.size();
            for (int l:r) signature+=mix(h[slot(l)]);
            for (int l:r) next[slot(l)]+=mix(signature);
            fuel-=int(r.size())+1;
        }
        h.swap(next);
    }

    // The mate of x has the reversed pair of colour signatures. Common
    // unindividualized vertices default to the identity. If a necessary
    // image remains ambiguous, split its cell and recurse.
    Row search(Colours left,Colours right,int x,int y,int depth) {
        if (depth>=6 || ++nodes>120 || fuel<=0) return {};
        int n=s.t.n;
        U a=mix(2*depth+11), b=mix(2*depth+12);
        left[slot(x)]=right[slot(y)]=a;
        left[slot(y)]=right[slot(x)]=b;
        for (int step=0;step<6;++step) {
            refine(left); refine(right);
            if ((fuel-=4*n)<0) return {};
        }
        auto tag=[&](int v)->Key {
            return {left[slot(v)],left[slot(-v)],right[slot(v)],right[slot(-v)]};
        };
        std::map<Key,Row> cells;
        Row moved;
        for (int v=1;v<=n;++v) {
            auto k=tag(v);
            if (k[0]==k[2] && k[1]==k[3]) continue;
            if (moved.size()>=512) return {};
            moved.push_back(v);
            cells[k].push_back(v);
            cells[tag(-v)].push_back(-v);
        }
        Row mate(n+1), options;
        int split=0;
        for (int v:moved) {
            auto k=tag(v);
            Key wanted{k[2],k[3],k[0],k[1]};
            auto it=cells.find(wanted);
            if (it==cells.end() || cells.at(k).size()!=it->second.size()) return {};
            Row pool;
            for (int l:it->second) if (std::abs(l)!=v) pool.push_back(l);
            if (pool.empty()) return {};
            if (pool.size()==1) mate[v]=pool[0];
            else if (!split || pool.size()<options.size()) { split=v; options.swap(pool); }
        }
        if (split) {
            for (int l:options) {
                if (fuel<=0 || nodes>=120) break;
                auto pair=search(left,right,split,l,depth+1);
                if (!pair.empty()) return pair;
            }
            return {};
        }
        if (mate[std::abs(x)]!=(x>0?y:-y)) return {};
        Row from,to;
        for (int v:moved) {
            int l=mate[v];
            if (!l || mate[std::abs(l)]!=(l>0?v:-v)) return {};
            if (v<std::abs(l)) { from.push_back(v); to.push_back(l); }
        }
        Action action;
        if (from.size()<2 || !s.check(from,to,action)) return {};
        return mate;
    }

    Rows discover() {
        if (s.t.n>30000 || s.t.n<6) return {};
        std::map<std::pair<U,U>,Row> classes;
        for (int v=1;v<=s.t.n;++v) if (!s.incident[v].empty()) {
            U a=s.colour[slot(v)], b=s.colour[slot(-v)];
            classes[std::minmax(a,b)].push_back(a<=b?v:-v);
        }
        Rows seeds;
        for (auto &item:classes) if (item.second.size()>=3 && item.second.size()<=128)
            seeds.push_back(std::move(item.second));
        std::stable_sort(seeds.begin(),seeds.end(),[&](const Row &a,const Row &b){
            return s.incident[std::abs(a[0])].size()>s.incident[std::abs(b[0])].size();
        });
        for (const Row &seed:seeds) {
            if (fuel<=0 || nodes>=120) break;
            Row first;
            Rows group;
            for (size_t j=1;j<seed.size() && fuel>0 && nodes<120;++j) {
                auto p=search(s.colour,s.colour,seed[0],seed[j],0);
                if (p.empty()) continue;
                if (first.empty()) { first.swap(p); continue; }
                // The intersection of two star supports is the anchor.
                // All further leaves must be fresh and move only the anchor.
                Row anchor;
                for (int v=1;v<=s.t.n;++v) if (p[v] && first[v]) anchor.push_back(v);
                if (anchor.size()<2 || (!group.empty() && group[0]!=anchor)) continue;
                auto image=[&](const Row &perm,Row &out) {
                    if (std::count_if(perm.begin(),perm.end(),[](int x){return x!=0;})
                        !=2*int(anchor.size())) return false;
                    for (int v:anchor) {
                        if (std::binary_search(anchor.begin(),anchor.end(),std::abs(perm[v]))) return false;
                        out.push_back(perm[v]);
                    }
                    return true;
                };
                Row b,d;
                if (!image(first,b) || !image(p,d)) continue;
                if (group.empty()) group={anchor,b};
                Row seen(s.t.n+1);
                for (const auto &block:group) for (int l:block) seen[std::abs(l)]=1;
                if (std::none_of(d.begin(),d.end(),[&](int l){return seen[std::abs(l)];}))
                    group.push_back(std::move(d));
                if (group.size()>=64) break;
            }
            if (group.size()>=3) return group;
        }
        return {};
    }
};
