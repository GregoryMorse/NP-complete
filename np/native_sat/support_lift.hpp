// Conditional propagation and parity lifting for disjoint signed choice rows.
// Search works on compacted graphs. Every hint refers back to the full input.
struct Lift {
    using Hints = std::vector<Word>;
    struct Step { List goal; Hints hints; };
    Graph &g;
    Sources &src;
    int start;
    std::vector<Step> steps;
    std::map<int,List> original;
    List unit;
    int64_t fuel=300000000;
    size_t positions=0;
    int stalled=0;
    int probes=0, failed=0, conditional=0, links=0, tables=0, bits=0, equations=0;
    int lifted=0, merges=0, odd=0;
    std::string first, second;
    static void need(bool b) { if (!b) throw Stop{}; }
    void charge(int64_t n) { if ((fuel-=n)<0) throw Stop{}; }

    Lift(Graph &graph,Sources &sources,const std::vector<Batch> &plans):
        g(graph),src(sources),start(g.st.clauses),unit(g.st.active) {
        for (auto &row:g.rows) {
            auto &v=original[row.id];
            for (int x:row.choices) for (int a:g.twins[x]) v.push_back(a);
        }
        // Trace::expand visits each member in this order for a unit lemma.
        for (auto &batch:plans) for (auto &l:batch) {
            check(l.path.size()==1 && l.tree.children.empty());
            for (int a:g.twins[l.path[0]]) unit[a]=++start;
        }
    }

    // Large tokens name an input binary. Only the used pairs need IDs.
    Word binary(int a,int b) {
        check(a!=b && g.edge(a,b));
        src.reason(a,b);
        return key(a+1,b+1);
    }
    int add(List goal,Hints h) {
        positions+=h.size();
        need(steps.size()+size_t(start-g.st.clauses)<MAX_STEPS &&
             positions<MAX_HINTS && goal.size()<=32 && h.size()<=WIDTH+32);
        steps.push_back({std::move(goal),std::move(h)});
        return start+int(steps.size());
    }
    void emit(Trace &out) {
        check(out.id==start);
        for (auto &step:steps) {
            List hints;
            for (Word h:step.hints) {
                int id=(h>>32)?src.reason(int(h>>32)-1,int(unsigned(h))-1):int(h);
                check(id>0 && id<=out.id);
                hints.push_back(id);
            }
            ++out.id;
            out.write(step.goal,hints.data(),int(hints.size()));
        }
    }
    struct View {
        Graph &c;
        List slot, row;
        std::vector<List> rows;
        std::string summary;
        View(Graph &compact,Graph &base):c(compact),row(c.st.active,-1) {
            for (int l:c.lit) slot.push_back(base.lookup(l));
            std::map<int,int> widths;
            for (auto &r:c.rows) {
                List v;
                for (int x:r.choices) for (int a:c.twins[x]) {
                    check(row[a]<0);
                    row[a]=int(rows.size());
                    v.push_back(a);
                }
                widths[int(v.size())]++;
                rows.push_back(std::move(v));
            }
            std::ostringstream s;
            s<<"{\"active\":"<<c.st.active<<",\"classes\":"<<c.st.groups
             <<",\"dense\":"<<(c.st.dense?"true":"false")<<",\"edges\":"<<c.st.edges
             <<",\"widths\":{";
            bool sep=false;
            for (auto [w,n]:widths) {
                if (sep) s<<",";
                s<<"\""<<w<<"\":"<<n;
                sep=true;
            }
            summary=s.str()+"}}";
        }
    };

    // Remove choices incompatible with the hypothesis. On each changed
    // row, only neighbors of the first live choice can lose all support.
    // A row of size zero is a conflict. Record causes, not full proof trees.
    bool propagate(const View &v,int root) {
        auto &c=v.c;
        List why(c.st.active,-1), queue;
        std::vector<char> marked(c.st.rows);
        auto kill=[&](int a,int r) {
            check(why[a]==-1);
            why[a]=r;
            int k=v.row[a];
            if (!marked[k]) { marked[k]=true; queue.push_back(k); }
        };
        auto neighbors=[&](int a,auto apply) {
            if (c.stride) {
                charge(c.stride);
                for (int j=0;j<c.stride;++j)
                    for (Word w=c.dense[a*c.stride+j];w;w&=w-1)
                        apply(j*64+__builtin_ctzll(w));
            } else {
                charge(c.sparse[a].size());
                for (int b:c.sparse[a]) apply(b);
            }
        };
        for (int a=0;a<c.st.active;++a) if (unit[v.slot[a]]) kill(a,-3);
        if (root>=0) neighbors(root,[&](int a){if (why[a]==-1) kill(a,-2);});
        int conflict=-1;
        List losses;
        for (size_t t=0;t<queue.size();++t) {
            int i=queue[t];
            marked[i]=false;
            List live;
            for (int a:v.rows[i]) if (why[a]==-1) live.push_back(a);
            if (live.empty()) { conflict=i; break; }
            neighbors(live.front(),[&](int a){
                if (why[a]!=-1 || v.row[a]==i) return;
                for (size_t j=1;j<live.size();++j) {
                    charge(1);
                    if (!c.edge(a,live[j])) return;
                }
                kill(a,i);
                losses.push_back(a);
                if (a==root) conflict=i;
            });
            if (conflict>=0) break;
        }
        if (root>=0 && conflict<0) return false;
        int x=root<0?-1:v.slot[root];
        // Backward slice of the conditional conflict. The proof of -x
        // needs only the blockers used in this slice.
        std::vector<char> used(c.st.active,root<0);
        auto mark=[&](int a,int i) {
            for (int b:v.rows[i]) {
                if (unit[v.slot[b]] || why[b]==-2 || (a>=0 && c.edge(a,b))) continue;
                check(why[b]>=0);
                used[b]=true;
            }
        };
        if (root>=0) {
            mark(root,conflict);
            for (auto it=losses.rbegin();it!=losses.rend();++it)
                if (used[*it]) mark(*it,why[*it]);
        }
        List proof(g.st.active);
        auto justify=[&](int a,int r,List goal){
            Hints reasons;
            int id=c.rows[r].id;
            for (int b:original.at(id)) {
                if (unit[b]) reasons.push_back(unit[b]);
                else if (x>=0 && g.edge(x,b)) reasons.push_back(binary(x,b));
                else if (a>=0 && g.edge(a,b)) reasons.push_back(binary(a,b));
                else { check(proof[b]); reasons.push_back(proof[b]); }
            }
            reasons.push_back(id);
            return add(std::move(goal),std::move(reasons));
        };
        for (int a:losses) if (used[a]) {
            int y=v.slot[a];
            if (x<0) unit[y]=justify(y,why[a],{-g.lit[y]});
            else {
                proof[y]=justify(y,why[a],{-g.lit[x],-g.lit[y]});
                ++conditional;
            }
        }
        if (x>=0) unit[x]=justify(x,conflict,{-g.lit[x]});
        else if (conflict>=0) justify(-1,conflict,{});
        return conflict>=0;
    }
    // Each equation stores a clause ID for every forbidden assignment.
    using Eq = atlas::ParityTable;
    static List deny(const List &vars,int mask) {
        List clause;
        for (size_t j=0;j<vars.size();++j)
            clause.push_back(mask>>j & 1 ? -vars[j] : vars[j]);
        return clause;
    }
    static int parity(int x) { return __builtin_parity(unsigned(x)); }

    std::vector<Eq> project(const View &v) {
        auto &c=v.c;
        List small, label(c.st.rows,-1), val(c.st.active,-1), ref(c.st.active);
        for (int i=0;i<c.st.rows;++i) if (v.rows[i].size()==2) small.push_back(i);
        need(!small.empty() && small.size()<=1024);
        // z is a signed literal of the representative row. Under z or
        // -z propagate the selected choice through a bijection of pairs.
        for (int i:small) if (label[i]<0) {
            ++bits;
            int z=c.lit[v.rows[i][1]];
            List queue{i};
            label[i]=z;
            val[v.rows[i][0]]=0;
            val[v.rows[i][1]]=1;
            auto imply=[&](int row,int a,int parent,int blocked) {
                Hints hints;
                if (parent>=0) {
                    if (ref[parent]) hints.push_back(ref[parent]);
                    hints.push_back(binary(v.slot[parent],v.slot[blocked]));
                }
                int id=c.rows[row].id;
                for (int b:original.at(id)) if (unit[b]) hints.push_back(unit[b]);
                hints.push_back(id);
                ref[a]=add({val[a]?-z:z,c.lit[a]},std::move(hints));
            };
            imply(i,v.rows[i][0],-1,-1);
            for (size_t n=0;n<queue.size();++n) {
                const auto &p=v.rows[queue[n]];
                for (int j:small) if (label[j]<0) {
                    int a=v.rows[j][0], b=v.rows[j][1];
                    if (c.edge(p[0],a)) std::swap(a,b);
                    if (!c.edge(p[0],b) || !c.edge(p[1],a) ||
                        c.edge(p[0],a) || c.edge(p[1],b)) continue;
                    ++links;
                    label[j]=z;
                    val[a]=val[p[0]];
                    val[b]=val[p[1]];
                    imply(j,a,p[0],b);
                    imply(j,b,p[1],a);
                    queue.push_back(j);
                }
            }
        }
        std::set<std::pair<List,int>> known;
        std::vector<Eq> eq;
        for (int w=0;w<c.st.rows;++w) {
            auto &wide=v.rows[w];
            if (wide.size()<3) continue;
            std::map<int,int> selectors;
            for (int j:small) {
                charge(wide.size());
                int a=v.rows[j][0], b=v.rows[j][1];
                if (std::all_of(wide.begin(),wide.end(),[&](int x){
                    return c.edge(x,a)!=c.edge(x,b);
                })) selectors.emplace(label[j],j);
            }
            if (selectors.size()<2 || selectors.size()>8) continue;
            Eq e;
            int size=1<<selectors.size();
            e.ids.resize(size);
            for (auto [z,j]:selectors) e.vars.push_back(z);
            std::set<int> seen;
            for (int x:wide) {
                int mask=0, k=0;
                for (auto [z,j]:selectors) {
                    int a=v.rows[j][0];
                    mask|=(val[a]^int(c.edge(x,a)))<<k++;
                }
                seen.insert(mask);
            }
            if (int(seen.size())!=size/2) continue;
            e.rhs=parity(*seen.begin());
            if (!std::all_of(seen.begin(),seen.end(),[&](int m){return parity(m)==e.rhs;})) continue;
            ++tables;
            if (!known.emplace(e.vars,e.rhs).second) continue;
            for (int mask=0;mask<size;++mask) if (parity(mask)!=e.rhs) {
                Hints hints;
                List forcing;
                int k=0;
                for (auto [z,j]:selectors) {
                    int a=v.rows[j][0];
                    if (val[a]!=(mask>>k&1)) a=v.rows[j][1];
                    ++k;
                    if (ref[a]) hints.push_back(ref[a]);
                    forcing.push_back(v.slot[a]);
                }
                int id=c.rows[w].id;
                for (int a:original.at(id)) {
                    if (unit[a]) { hints.push_back(unit[a]); continue; }
                    auto it=std::find_if(forcing.begin(),forcing.end(),
                                         [&](int b){return g.edge(a,b);});
                    check(it!=forcing.end());
                    hints.push_back(binary(a,*it));
                }
                hints.push_back(id);
                e.ids[mask]=add(deny(e.vars,mask),std::move(hints));
                ++lifted;
            }
            eq.push_back(std::move(e));
        }
        equations=int(eq.size());
        return eq;
    }

    // For a forbidden boundary assignment, split on all shared variables
    // except the last. The two tables force opposite values of that last bit.
    Eq join(const Eq &a,const Eq &b) {
        Eq e;
        List shared;
        auto out=std::back_inserter(e.vars);
        std::set_symmetric_difference(a.vars.begin(),a.vars.end(),b.vars.begin(),b.vars.end(),out);
        std::set_intersection(a.vars.begin(),a.vars.end(),b.vars.begin(),b.vars.end(),
                              std::back_inserter(shared));
        need(!shared.empty() && e.vars.size()+shared.size()<=20);
        e.rhs=a.rhs^b.rhs;
        e.ids.resize(1<<e.vars.size());
        List order=e.vars;
        order.insert(order.end(),shared.begin(),shared.end());
        auto bit_index=[&](const List &vars) {
            List loc;
            for (int x:order) {
                auto p=std::find(vars.begin(),vars.end(),x);
                loc.push_back(p==vars.end()?0:1<<int(p-vars.begin()));
            }
            return loc;
        };
        List u=bit_index(a.vars), v=bit_index(b.vars);
        for (int m=0;m<int(e.ids.size());++m) if (parity(m)!=e.rhs) {
            List goal=deny(e.vars,m);
            int x=0,y=0;
            for (int w=m;w;w&=w-1) {
                int j=__builtin_ctz(unsigned(w));
                x|=u[j]; y|=v[j];
            }
            auto split=[&](auto &self,int p,int q)->int {
                int j=int(goal.size());
                if (j+1==int(order.size())) {
                    if (parity(p)==a.rhs) p|=u[j];
                    if (parity(q)==b.rhs) q|=v[j];
                    check(a.ids[p] && b.ids[q] && bool(p&u[j])!=bool(q&v[j]));
                    return add(goal,{Word(a.ids[p]),Word(b.ids[q])});
                }
                goal.push_back(order[j]);
                int lo=self(self,p,q);
                goal.back()=-order[j];
                int hi=self(self,p|u[j],q|v[j]);
                goal.pop_back();
                return add(goal,{Word(lo),Word(hi)});
            };
            e.ids[m]=split(split,x,y);
        }
        ++merges;
        return e;
    }

    // Bounded subset DP chooses a merge tree by number of RUP additions.
    // Only the concrete emitted proof is needed for soundness.
    void close(const std::vector<Eq> &eq) {
        need(!eq.empty() && eq.size()<=12);
        int n=1<<eq.size(), goal=0;
        List cost(n,MAX_STEPS+1), cut(n), sign(n);
        std::vector<List> boundary(n);
        for (int m=1;m<n;++m) {
            int k=m&-m, j=__builtin_ctz(unsigned(k));
            const auto &before=boundary[m^k], &vars=eq[j].vars;
            std::set_symmetric_difference(before.begin(),before.end(),vars.begin(),vars.end(),
                                          std::back_inserter(boundary[m]));
            sign[m]=sign[m^k]^eq[j].rhs;
            if (m==k) { cost[m]=0; continue; }
            int width=int(boundary[m].size());
            for (int a=(m-1)&m;a>m/2;a=(a-1)&m) {
                int b=m^a;
                if (cost[a]+cost[b]>=cost[m]) continue;
                int common=(int(boundary[a].size()+boundary[b].size())-width)/2;
                if (!common || width+common>20) continue;
                int count=(1<<std::max(0,width-1))*((1<<common)-1);
                int total=cost[a]+cost[b]+count;
                if (total<cost[m]) { cost[m]=total; cut[m]=a; }
            }
            if (!width && sign[m] && cost[m]<cost[goal]) goal=m;
        }
        need(goal && cost[goal]+int(steps.size())+start-g.st.clauses<=MAX_STEPS);
        odd=pop(goal);
        auto build=[&](auto &self,int m)->Eq {
            if (!cut[m]) return eq[__builtin_ctz(unsigned(m))];
            Eq left=self(self,cut[m]), right=self(self,m^cut[m]);
            return join(left,right);
        };
        int before=int(steps.size());
        Eq last=build(build,goal);
        check(last.vars.empty() && last.rhs && last.ids[0] &&
              cost[goal]==int(steps.size())-before);
    }
    std::string projection="[]";
    bool run(std::vector<Eq> *tables_out, bool adaptive) {
        for (int a=0;a<g.st.active;++a)
            need(g.incidence[a].size()==1 && g.opposite[a]<0);
        {
            Stats stats;
            Graph compact(g,unit,stats);
            View v(compact,g);
            first=v.summary;
            for (auto &row:v.rows) {
                if (row.size()>24) continue;
                for (int x:row) {
                    if (unit[v.slot[x]]) continue;
                    if (std::count_if(row.begin(),row.end(),[&](int a){
                        return !unit[v.slot[a]];
                    })<=2) break;
                    // In auto mode, stop if the first quarter of the probe
                    // budget left a sparse residual with little progress.
                    // Measure against the post-unary population. Large
                    // populations alone can still collapse after a probe.
                    if (adaptive && probes==32 && stats.active>12288) {
                        int live=0;
                        for (int a:v.slot) if (!unit[a]) ++live;
                        if (live>12288 && 2*live>stats.active) {
                            stalled=live;
                            return false;
                        }
                    }
                    need(++probes<=128);
                    if (propagate(v,x)) {
                        ++failed;
                        if (propagate(v,-1)) return true;
                    }
                }
            }
        }
        Stats stats;
        Graph compact(g,unit,stats);
        View v(compact,g);
        second=v.summary;
        auto eq=project(v);
        std::ostringstream result;
        result<<"[";
        for (size_t i=0;i<eq.size();++i) {
            if (i) result<<",";
            result<<"{\"rhs\":"<<eq[i].rhs<<",\"literals\":[";
            for (size_t j=0;j<eq[i].vars.size();++j) {
                if (j) result<<",";
                result<<eq[i].vars[j];
            }
            result<<"]}";
        }
        projection=result.str()+"]";
        if (tables_out) {
            *tables_out=std::move(eq);
            return false; // The caller must certify cancellation before committing.
        }
        close(eq);
        return true;
    }
    void report() const {
        std::ostringstream s;
        s<<"{\"unary\":"<<(first.empty()?"null":first)
         <<",\"compacted\":"<<(second.empty()?"null":second)
         <<",\"stalled\":"<<stalled<<",\"probes\":"<<probes<<",\"failed\":"<<failed
         <<",\"conditional\":"<<conditional<<",\"links\":"<<links
         <<",\"bits\":"<<bits<<",\"tables\":"<<tables
         <<",\"equations\":"<<equations<<",\"lifted\":"<<lifted
         <<",\"projection\":"<<projection<<",\"core\":"<<odd<<",\"merges\":"<<merges<<"}";
        g.st.residual=s.str();
    }
};
