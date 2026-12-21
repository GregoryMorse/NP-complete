// Transport a disjunction of alternative covers through guarded implications.
// A cover q says "each bin contains a true state". A common switch branches
// the whole cover. A bijection of bins changes no cover. Equal images merge.
#include "choices.hpp"
#include <set>

namespace atlas::choices {
namespace {
struct Cover {
    int q;
    std::map<Row,int> bins;  // X -> clause (-q or X)
};
struct Arc { int target,id; };
struct Walk {
    const Cells &c;
    Trace t;
    std::vector<std::map<int,Arc>> next;
    Row units;
    int fuel=3000000, layers=0;

    explicit Walk(const Cells &c):c(c),t(c.p),next(c.owners.size()),units(next.size()) {
        for (int id=1;id<=t.offset;++id) {
            const auto &r=c.row(id);
            if (r.size()==1) units[slot(r[0])]=id;
            if (r.size()!=3) continue;
            for (int i=0;i<3;++i) {
                int g=-r[i],a=r[(i+1)%3],b=r[(i+2)%3];
                if (c.owners[slot(g)].empty() || std::abs(a)==std::abs(b) ||
                    std::abs(g)==std::abs(a) || std::abs(g)==std::abs(b)) continue;
                next[slot(-a)].emplace(g,Arc{b,id});
                next[slot(-b)].emplace(g,Arc{a,id});
            }
        }
    }

    template<class Map> int covered(const Map &arcs) {
        for (const auto &edge:arcs) for (int id:c.owners[slot(edge.first)]) {
            const Row &r=c.row(id);
            if ((fuel-=int(r.size()))<0) throw Limit{};
            if (std::all_of(r.begin(),r.end(),[&](int g){return arcs.count(g);})) return id;
        }
        throw Limit{};
    }

    struct Image { Row bin, hints; };
    Image transport(const Row &bin,int source,int guard) {
        Image out;
        for (int x:bin) {
            if (--fuel<0) throw Limit{};
            const auto &edges=next[slot(x)];
            auto it=edges.find(guard);
            if (it==edges.end()) throw Limit{};
            out.bin.push_back(it->second.target);
            out.hints.push_back(it->second.id);
        }
        std::sort(out.bin.begin(),out.bin.end());
        out.bin.erase(std::unique(out.bin.begin(),out.bin.end()),out.bin.end());
        out.hints.push_back(source);
        return out;
    }

    int imply(int q,int g,const Row &bin,Row hints) {
        Row clause{-q};
        if (g) clause.push_back(-g);
        clause.insert(clause.end(),bin.begin(),bin.end());
        return t.add(std::move(clause),std::move(hints));
    }

    // One guard row used by all bins. Introduce z <-> q AND g, then
    // derive each new bin from z using the old bin and one arc per state.
    void branch(const Cover &old,int id,std::vector<Cover> &out) {
        Row clause{-old.q}, hints;
        for (int g:c.row(id)) {
            int z=++t.vars;
            int a=t.add({-z,old.q}), b=t.add({-z,g});
            hints.push_back(t.add({z,-old.q,-g},{-a,-b}));
            clause.push_back(z);
            Cover piece{z,{}};
            for (const auto &[bin,source]:old.bins) {
                auto img=transport(bin,source,g);
                Row why{a,b};
                why.insert(why.end(),img.hints.begin(),img.hints.end());
                piece.bins[img.bin]=imply(z,0,img.bin,std::move(why));
            }
            out.push_back(std::move(piece));
        }
        hints.push_back(id);
        links.push_back(t.add(std::move(clause),std::move(hints)));
    }

    // If an entire incoming choice row brings (possibly different)
    // covered bins to the same image, that image is covered unconditionally.
    // Otherwise take the union of possible images of each source bin.
    void advance(const Cover &old,std::vector<Cover> &out) {
        if (old.bins.empty()) throw Limit{};
        std::vector<int> switches;
        for (const auto &entry:old.bins)
            switches.push_back(covered(next[slot(entry.first.front())]));
        // Independent local switches within a bin. Project away the
        // switch separately for each source state before taking the union.
        bool local=false;
        int idx=0;
        for (const auto &entry:old.bins) {
            for (int x:entry.first) for (int g:c.row(switches[idx]))
                if (!next[slot(x)].count(g)) local=true;
            ++idx;
        }
        if (local) {
            Cover projected{old.q,{}};
            for (const auto &[bin,source]:old.bins) {
                std::set<int> joined;
                Row hints;
                for (int x:bin) {
                    const auto &edges=next[slot(x)];
                    int id=covered(edges);
                    std::set<int> targets;
                    Row why;
                    for (int g:c.row(id)) {
                        const auto &arc=edges.at(g);
                        targets.insert(arc.target);
                        why.push_back(arc.id);
                    }
                    why.push_back(id);
                    hints.push_back(imply(x,0,Row(targets.begin(),targets.end()),std::move(why)));
                    joined.insert(targets.begin(),targets.end());
                }
                if (joined.size()>128) throw Limit{};
                Row y(joined.begin(),joined.end());
                hints.push_back(source);
                projected.bins[y]=imply(old.q,0,y,std::move(hints));
            }
            out.push_back(std::move(projected));
            links.push_back(0);
            return;
        }
        if (std::count(switches.begin(),switches.end(),switches.front())==int(switches.size())) {
            branch(old,switches.front(),out);
            return;
        }
        std::map<Row,std::map<int,int>> incoming;
        Cover coarse{old.q,{}}, fine{old.q,{}};
        int i=0;
        for (const auto &[bin,source]:old.bins) {
            int id=switches[i++];
            std::set<int> joined;
            Row hints;
            for (int g:c.row(id)) {
                auto img=transport(bin,source,g);
                int link=imply(old.q,g,img.bin,std::move(img.hints));
                incoming[img.bin][g]=link;
                joined.insert(img.bin.begin(),img.bin.end());
                hints.push_back(link);
            }
            if (joined.size()>128) throw Limit{};
            Row y(joined.begin(),joined.end());
            hints.push_back(id);
            coarse.bins[y]=imply(old.q,0,y,std::move(hints));
        }
        for (const auto &[y,guards]:incoming) {
            if (guards.size()<2) continue;
            int id=covered(guards);
            Row hints;
            for (int g:c.row(id)) hints.push_back(guards.at(g));
            hints.push_back(id);
            fine.bins[y]=imply(old.q,0,y,std::move(hints));
        }
        out.push_back(fine.bins.size()>=coarse.bins.size()?std::move(fine):std::move(coarse));
        // Identity link needs no proof. The old selector is retained.
        links.push_back(0);
    }

    Row links;
    bool solve(const Row &roots) {
        int initial=++t.vars, alive=t.add({initial});
        Cover first{initial,{}};
        for (int x:roots) first.bins[{x}]=imply(initial,0,{x},{units[slot(x)]});
        std::vector<Cover> active{std::move(first)};
        for (;layers<128;++layers) {
            Row dead;
            for (const auto &alt:active) for (const auto &[bin,id]:alt.bins) {
                Row hints;
                for (int x:bin) if (int unit=units[slot(-x)]) hints.push_back(unit);
                if (hints.size()==bin.size()) {
                    hints.push_back(id);
                    dead.push_back(t.add({-alt.q},std::move(hints)));
                    break;
                }
            }
            if (dead.size()==active.size()) {
                dead.push_back(alive);
                t.add({},std::move(dead));
                return true;
            }
            links.clear();
            std::vector<Cover> parts;
            for (const auto &alt:active) advance(alt,parts);
            std::map<Rows,Row> groups;
            for (int i=0;i<int(parts.size());++i) {
                Rows key;
                for (const auto &pair:parts[i].bins) key.push_back(pair.first);
                groups[key].push_back(i);
            }
            if (groups.size()>64) return false;
            active.clear();
            Row selectors, reasons;
            for (const auto &[key,indices]:groups) {
                Row inputs;
                for (int i:indices) inputs.push_back(parts[i].q);
                if (inputs.size()==1) active.push_back(std::move(parts[indices[0]]));
                else {
                    int def=t.offset+int(t.steps.size())+1;
                    int y=t.disjunction(inputs,reasons);
                    Cover merged{y,{}};
                    for (const auto &bin:key) {
                        Row hints;
                        for (int i:indices) hints.push_back(parts[i].bins.at(bin));
                        hints.push_back(def);
                        merged.bins[bin]=imply(y,0,bin,std::move(hints));
                    }
                    active.push_back(std::move(merged));
                }
                selectors.push_back(active.back().q);
            }
            for (int id:links) if (id) reasons.push_back(id);
            reasons.push_back(alive);
            alive=t.add(std::move(selectors),std::move(reasons));
        }
        return false;
    }
};
} // namespace

bool propagate(const Cells &c,Stats &st,FILE *proof,bool lrat) {
    Walk w(c);
    // Signed forward and dual backward waves. Try the smaller boundary
    // first. No reliance on variable, clause or layer order.
    Row roots;
    for (const auto &r:c.p.rows) if (r.size()==1 && !w.next[slot(r[0])].empty())
        roots.push_back(r[0]);
    if (roots.empty() || roots.size()>256) return false;
    Row a,b;
    std::vector<bool> live(w.next.size());
    Row queue{roots.front()};
    live[slot(roots.front())]=true;
    for (size_t i=0;i<queue.size();++i)
        for (auto &edge:w.next[slot(queue[i])]) {
            int y=edge.second.target;
            if (!live[slot(y)]) { live[slot(y)]=true; queue.push_back(y); }
        }
    for (int x:roots) (live[slot(-x)]?b:a).push_back(x);
    // A cycle can reach every negated root, including the first one's.
    // Choose the smaller nonempty boundary even when all roots went to b.
    if (a.empty() || (!b.empty() && b.size()<a.size())) a.swap(b);
    if (!w.solve(a) || !w.t.finish(proof,lrat,st)) return false;
    st.layers=w.layers;
    st.blocks=int(c.ids.size());
    return true;
}
} // namespace atlas::choices
