// Pair coordinates share variables across transpositions. The key of
// label j in pass i uses only its edges to labels below i. The payload
// moves the entire transposition, including the edge {i,j} if necessary.
struct Matrix {
    Rows edge;
    int arity=0;  // 1 for undirected or antisymmetric, 2 for directed
    int size() const { return int(edge.size()); }

    bool valid() {
        int n=size();
        if (n<4 || n>64) return false;
        int kind=0;
        Row vars;
        for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
            int a=edge[i][j],b=edge[j][i];
            if (!a || !b) return false;
            int type=(a==b ? 1 : a==-b ? -1 : 2);
            if (kind && kind!=type) return false;
            kind=type;
            vars.push_back(std::abs(a));
            if (type==2) vars.push_back(std::abs(b));
        }
        std::sort(vars.begin(),vars.end());
        arity=std::abs(kind);
        return std::adjacent_find(vars.begin(),vars.end())==vars.end();
    }
    Row key(int i,int j,int width) const {
        Row out;
        for (int a=0;a<i;++a) {
            out.push_back(edge[a][j]);
            if (arity==2) out.push_back(edge[j][a]);
        }
        out.resize(std::min(width,int(out.size())));
        return out;
    }
    std::pair<Row,Row> swap(int i,int j) const {
        Row a,b;
        for (int r=0;r<size();++r) if (r!=i && r!=j) {
            a.push_back(edge[r][i]);
            b.push_back(edge[r][j]);
            if (arity==2) {
                a.push_back(edge[i][r]);
                b.push_back(edge[j][r]);
            }
        }
        int x=edge[i][j],y=edge[j][i];
        if (x!=y) { a.push_back(x); b.push_back(y); }
        return {a,b};
    }
};

// Candidate shapes are untrusted. A star family with exactly two
// occurrences of each edge gives K_n or, for row/column encodings,
// K_{n,n} minus a perfect matching. Match each row to its missing column.
struct PairFinder {
    Search &s;
    int fuel=2000000;
    explicit PairFinder(Search &s):s(s) {}

    template<class Try> bool stars(Try attempt) {
        Rows bucket(64);
        for (int i=1;i<=s.t.m;++i) {
            int w=int(s.t.db[i].size());
            if (w>=3 && w<64 && bucket[w].size()<=2048) bucket[w].push_back(i);
        }
        for (int w=63;w>=3;--w) {
            const Row &ids=bucket[w];
            int n=w+1;
            if (int(ids.size())<n || ids.size()>2048) continue;
            std::unordered_map<int,Row> incident;
            for (int i:ids) for (int x:s.t.db[i]) incident[std::abs(x)].push_back(i);
            std::map<int,std::map<int,int>> adj;
            for (int i:ids) for (int x:s.t.db[i]) {
                const Row &at=incident[std::abs(x)];
                if (at.size()==2) adj[i].emplace(at[0]^at[1]^i,x);
            }
            std::unordered_map<int,bool> seen;
            for (int root:ids) if (!seen[root]) {
                Row comp{root},left{root},right;
                seen[root]=true;
                bool full=true;
                for (size_t j=0;j<comp.size();++j) {
                    const auto &links=adj[comp[j]];
                    if (int(links.size())!=w) full=false;
                    for (auto [v,x]:links) if (!seen[v]) {
                        seen[v]=true;
                        comp.push_back(v);
                    }
                }
                if (!full || (int(comp.size())!=n && int(comp.size())!=2*n)) continue;
                Matrix a{Rows(n,Row(n))};
                if (int(comp.size())==n) {
                    for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (i!=j)
                        a.edge[i][j]=adj.at(comp[i]).at(comp[j]);
                } else {
                    right.assign(comp.begin()+1,comp.begin()+n);
                    // The single other common neighbour of this side
                    // with zero row incidences is the missing column.
                    for (int z=n;z<2*n;++z) {
                        int v=comp[z];
                        bool same=false;
                        for (int y:right) if (adj[v].count(y)) { same=true; break; }
                        if (same) left.push_back(v);
                        else right.push_back(v);
                    }
                    if (int(left.size())!=n || int(right.size())!=n) continue;
                    for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (i!=j) {
                        int x=0;
                        for (int y:right) if (!adj[left[j]].count(y) && adj[left[i]].count(y))
                            x=adj[left[i]][y];
                        a.edge[i][j]=x;
                    }
                }
                if (a.valid() && attempt(a)) return true;
            }
        }
        return false;
    }

    // A ternary triangle containing the anchor edge names a pair of
    // spokes. Two spokes on the same side determine the third edge.
    int third(int x,int y) {
        int match=0;
        for (int id:s.incident[std::abs(x)]) {
            if (--fuel<0) return 0;
            const auto &c=s.t.db[id];
            if (c.size()!=3 || std::find(c.begin(),c.end(),x)==c.end() ||
                std::find(c.begin(),c.end(),y)==c.end()) continue;
            for (int z:c) if (z!=x && z!=y) {
                if (match && z!=match) return 0;
                match=z;
            }
        }
        return match;
    }
    template<class Try> bool triangles(Try attempt) {
        int probes=0;
        for (int i=1;i<=s.t.n;++i) for (int x:{i,-i}) {
            if (fuel<0 || probes>=64) return false;
            const Row &inc=s.incident[i];
            if (inc.size()<2 || inc.size()>512) continue;
            Rows ends;
            for (int id:inc) {
                if (--fuel<0) return false;
                const auto &r=s.t.db[id];
                if (r.size()!=3 || std::find(r.begin(),r.end(),x)==r.end()) continue;
                Row pair;
                for (int l:r) if (l!=x) pair.push_back(l);
                ends.push_back(std::move(pair));
            }
            if (ends.size()<2 || ends.size()>62) continue;
            ++probes;
            int n=2+int(ends.size());
            Matrix a{Rows(n,Row(n))};
            auto &m=a.edge;
            m[0][1]=m[1][0]=x;
            bool valid=true;
            for (int j=2;j<n && valid;++j) {
                int u=ends[j-2][0],v=ends[j-2][1];
                if (j>2 && !third(m[0][2],u)) std::swap(u,v);
                m[0][j]=m[j][0]=u;
                m[1][j]=m[j][1]=v;
                for (int r=2;r<j;++r) {
                    int z=third(m[0][r],u);
                    if (!z || z!=third(m[1][r],v)) { valid=false; break; }
                    m[r][j]=m[j][r]=z;
                }
            }
            if (valid && a.valid() && attempt(a)) return true;
        }
        return false;
    }
};
