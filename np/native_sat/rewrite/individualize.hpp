// Bounded paired individualization/refinement. Search for signed block
// transpositions only. Colours may collide and rounds can stop early.
// Search::check is the authority on the original clauses.
struct Individualize {
    Search &s;
    int64_t fuel=10000000;
    int nodes=0;
    using Key=std::array<U,4>;

    // The common baseline is Search::colour. On an untouched vertex
    // both copies have that same colour, so there is no delta to send.
    // Equal contributions are discarded on both sides. This is a local
    // proposer, not a claim of reaching the equitable partition.
    Row visited, marked;
    int tick=0, scanned=0;
    Colours left,right,dl,dr;
    explicit Individualize(Search &s):s(s),visited(s.t.m+1),marked(s.t.n+1),
        left(s.colour),right(left),dl(left.size()),dr(left.size()) {}

    bool refine(Row &active) {
        Row touched;
        ++tick;
        auto mark=[&](int v) {
            if (marked[v]==tick) return;
            marked[v]=tick;
            touched.push_back(v);
            int i=slot(v);
            dl[i]=dl[i+1]=dr[i]=dr[i+1]=0;
        };
        for (int v:active) {
            mark(v);
            for (int id:s.incident[v]) {
                if (visited[id]==tick) continue;
                visited[id]=tick;
                const Row &cl=s.t.db[id];
                ++scanned;
                if ((fuel-=2*(1+int(cl.size())))<0) return false;
                U a=cl.size(), b=a;
                for (int l:cl) { a+=mix(left[slot(l)]); b+=mix(right[slot(l)]); }
                if (a==b) continue;
                for (int l:cl) {
                    mark(std::abs(l));
                    dl[slot(l)]+=mix(a);
                    dr[slot(l)]+=mix(b);
                }
            }
        }
        active.clear();
        for (int v:touched) {
            int i=slot(v);
            for (int j:{i,i+1}) {
                dl[j]+=mix(left[j]+3*mix(left[j^1]+1));
                dr[j]+=mix(right[j]+3*mix(right[j^1]+1));
            }
            if (dl[i]==dr[i] && dl[i+1]==dr[i+1]) {
                for (int j:{i,i+1}) left[j]=right[j]=s.colour[j];
            } else {
                for (int j:{i,i+1}) { left[j]=dl[j]; right[j]=dr[j]; }
                active.push_back(v);
            }
        }
        return active.size()<=4096;
    }

    // Re-seed from all individualized pairs on descent. No full-size
    // colour arrays are copied along the recursion stack.
    using Pins=std::vector<std::pair<int,int>>;
    Row search(Pins pins,int x,int y) {
        if (pins.size()>=6 || ++nodes>120 || fuel<=0) return {};
        int n=s.t.n;
        pins.emplace_back(x,y);
        Row moved;
        for (auto [u,v]:pins) {
            U a=mix(moved.size()+11), b=mix(moved.size()+12);
            left[slot(u)]=right[slot(v)]=a;
            left[slot(v)]=right[slot(u)]=b;
            moved.push_back(std::abs(u)); moved.push_back(std::abs(v));
        }
        auto reset=[&] {
            for (int v:moved) for (int l:{v,-v}) left[slot(l)]=right[slot(l)]=s.colour[slot(l)];
        };
        for (int step=0;step<6;++step) if (!refine(moved)) { reset(); return {}; }
        std::sort(moved.begin(),moved.end());
        auto tag=[&](int v)->Key {
            return {left[slot(v)],left[slot(-v)],right[slot(v)],right[slot(-v)]};
        };
        std::map<Key,Row> cells;
        for (int v:moved) {
            cells[tag(v)].push_back(v);
            cells[tag(-v)].push_back(-v);
        }
        std::vector<Key> keys;
        for (int v:moved) keys.push_back(tag(v));
        reset();
        size_t cursor=0;
        Row mate(n+1), options;
        int split=0;
        for (int v:moved) {
            auto k=keys[cursor++];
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
                auto pair=search(pins,split,l);
                if (!pair.empty()) return pair;
            }
            return {};
        }
        for (auto [u,v]:pins) if (mate[std::abs(u)]!=(u>0?v:-v)) return {};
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
        for (auto &item:classes) if (item.second.size()>=3)
            seeds.push_back(std::move(item.second));
        std::stable_sort(seeds.begin(),seeds.end(),[&](const Row &a,const Row &b){
            return s.incident[std::abs(a[0])].size()>s.incident[std::abs(b[0])].size();
        });
        for (const Row &seed:seeds) {
            if (fuel<=0 || nodes>=120) break;
            Row first;
            Rows group;
            for (size_t j=1;j<std::min<size_t>(seed.size(),65) && fuel>0 && nodes<120;++j) {
                auto p=search({},seed[0],seed[j]);
                if (p.empty()) continue;
                if (first.empty()) { first.swap(p); continue; }
                // The intersection of two star supports is the anchor.
                // All further leaves must be fresh and move only the anchor.
                Row anchor;
                for (int v=1;v<=s.t.n;++v) if (p[v] && first[v]) anchor.push_back(v);
                if (anchor.size()<2 || (!group.empty() && group[0]!=anchor)) continue;
                // On pair-indexed variables, swaps (ab),(ac) can
                // yield a valid S3 with the fixed edge opposite each
                // vertex in its block. Never add a leaf that changes
                // this anchor, even if the new swap alone is valid.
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
