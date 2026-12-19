#include "suffix.hpp"
#include <unordered_map>
#include <string_view>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace plan {
using Code=uint64_t;
struct Item {
    Code key, word;
    bool operator<(const Item &b) const {
        return key!=b.key?key<b.key:word<b.word;
    }
};
using It=vector<Item>::const_iterator;
using Labels=array<int,20>;

constexpr int middle=5;
int digit(Code key,int i) { return int(key>>(2*(19-i)))&3; }

Code encode(const Labels &a) {
    Code code=0;
    for (int v:a) code=(code<<2)|v;
    return code;
}

Code pack(const Word &w,int a,int b) {
    Code code=0;
    for (int i=a;i<b;++i) code=(code<<5)|w[i];
    return code;
}
void unpack(Word &w,int a,int b,Code code) {
    for (int i=b-1;i>=a;--i) { w[i]=int(code&31); code>>=5; }
}

struct Alphabet {
    struct Symbol { Row bits; And test; };
    struct Transfer { int src, pull[4], push[4]; };
    Labels start{},goal{},width{};
    Symbol symbol[20][4];
    Transfer move[18][20]{};
    explicit Alphabet(System &s) {
        for (int i=0;i<20;++i) {
            width[i]=read(); start[i]=read(); goal[i]=read();
            check(width[i]>=3 && width[i]<=4,"invalid alphabet");
            for (int j=0;j<width[i];++j) {
                Symbol &a=symbol[i][j];
                a.bits=input();
                Row lits;
                for (int x:a.bits) lits.push_back(s.wires[middle][abs(x)-1]*(x>0?1:-1));
                a.test.define(s.p,lits);
            }
        }
        for (auto &turn:move) for (int i=0;i<20;++i) {
            auto &u=turn[i];
            u.src=read();
            for (int j=0;j<width[i];++j) { u.pull[j]=read(); u.push[u.pull[j]]=j; }
        }
    }

    Labels step(Labels a,int m,bool forward) const {
        Labels b{};
        for (int j=0;j<20;++j) {
            const auto &u=move[m][j];
            if (forward) b[j]=u.push[a[u.src]];
            else b[u.src]=u.pull[a[j]];
        }
        return b;
    }

};

// Factor wire paths into two at-most-three-turn lemmas. At the outer
// endpoint a word implies a signed symbol. At the inner endpoint the
// guard transports a positive symbol backwards (or a negative one
// forwards by contraposition). Both are ordinary RUP over the raw wires.
struct Blocks {
    System &s;
    Alphabet &alpha;
    using Tags=array<array<And,4>,20>;
    using Ids=array<array<int,4>,20>;
    Tags early,late;
    struct Cache {
        unordered_map<Code,Ids> source,transport;
        Ids *lookup=nullptr, *bridge=nullptr;
    } left,right;
    bool raw;
    Blocks(System &s,Alphabet &a,bool raw):s(s),alpha(a),raw(raw) {
        if (raw) return;
        for (int t:{3,s.cut-3}) for (int i=0;i<20;++i) {
            for (int j=0;j<a.width[i];++j) {
                Row literals;
                for (int x:a.symbol[i][j].bits)
                    literals.push_back(s.wires[t][abs(x)-1]*(x>0?1:-1));
                (t==3?early:late)[i][j].define(s.p,literals);
            }
        }
    }

    void open(Trail &tr,bool yes) {
        if (raw) return;
        auto &c=yes?right:left;
        const Word &w=tr.word;
        int t=yes?s.cut-3:3;
        c.lookup=&c.source[yes?pack(w,t,s.cut):pack(w,0,t)];
        c.bridge=&c.transport[yes?pack(w,middle,t):pack(w,t,middle)];
        tr.why.clear();
    }

    // At turn m the symbol (i,j) pulls back to (a,b).
    void push(int &a,int &b,int m) const {
        for (int i=0;i<20;++i) {
            const auto &v=alpha.move[m][i];
            if (v.src==a) { b=v.push[b]; a=i; return; }
        }
        throw runtime_error("incomplete transfer");
    }

    void prove(Trail &tr,int i,int j,bool yes) {
        if (raw) {
            const auto &a=alpha.symbol[i][j];
            for (size_t k=0;k<a.bits.size();++k) {
                int x=a.bits[k];
                if (tr.bit(abs(x)-1)!=(x>0?1:-1)) {
                    check(!yes,"wrong preimage tag");
                    tr.why.push_back(a.test.no[k]);
                    return;
                }
            }
            check(yes,"ambiguous forward tag");
            tr.why.push_back(a.test.yes);
            return;
        }
        const auto &c=yes?right:left;
        const auto &w=tr.word;
        int t=yes?s.cut-3:3;
        int u=i,v=j;
        if (yes) for (int h=middle;h<t;++h) push(u,v,w[h]);
        else for (int h=middle-1;h>=t;--h) {
            const auto &r=alpha.move[w[h]][u];
            u=r.src; v=r.pull[v];
        }
        auto &tag=(yes?late:early)[u][v];
        auto &center=alpha.symbol[i][j].test;
        int &id=(*c.lookup)[u][v];
        if (!id) {
            Trail src(s,w,tr.source,t);
            auto &bits=alpha.symbol[u][v].bits;
            bool matched=true;
            for (size_t z=0;z<bits.size();++z) {
                int x=bits[z];
                if (src.bit(abs(x)-1)!=(x>0?1:-1)) {
                    matched=false;
                    src.why.push_back(tag.no[z]);
                    break;
                }
            }
            check(matched==yes,"inconsistent boundary tag");
            if (matched) src.why.push_back(tag.yes);
            Row cl=yes?s.guard(w,t,s.cut):s.guard(w,0,t);
            cl.push_back(yes?tag.var:-tag.var);
            id=s.p.add(cl,src.why);
        }
        int &link=(*c.bridge)[i][j];
        if (!link) {
            auto &end=yes?tag:center;
            auto &start=yes?center:tag;
            Row hints=end.no;
            int lo=min(t,middle), hi=max(t,middle);
            for (int h=lo;h<hi;++h) hints.push_back(s.layer[h].move[w[h]].face);
            for (int x:alpha.symbol[yes?u:i][yes?v:j].bits) {
                for (int h=hi-1;h>=lo;--h) {
                    auto &move=s.layer[h].move[w[h]];
                    hints.push_back(move.why[abs(x)-1][x<0]);
                    x=move.src[abs(x)-1]*(x>0?1:-1);
                }
            }
            hints.push_back(start.yes);
            Row cl=s.guard(w,lo,hi);
            cl.push_back(-end.var);
            cl.push_back(start.var);
            link=s.p.add(cl,hints);
        }
        tr.why.push_back(id);
        tr.why.push_back(link);
    }
};


// For a shared 20-symbol signature the separator needs the specific
// backwards word. The suffix refutation supplies a clause for each pair.
struct Exception {
    And complement;
    vector<And> tags;
    vector<Code> front,back;
    vector<Row> exclude;
    int define(System &s,Suffix &tail,It a,It b,It c,It d) {
        Row misses;
        Word w{};
        for (It i=c;i<d;++i) {
            back.push_back(i->word);
            unpack(w,middle,s.cut,i->word);
            Row lits;
            for (int t=middle;t<s.cut;++t) lits.push_back(s.layer[t].move[w[t]].lit);
            tags.emplace_back();
            tags.back().define(s.p,lits);
            misses.push_back(-tags.back().var);
        }
        complement.define(s.p,misses);
        for (It i=a;i<b;++i) {
            front.push_back(i->word);
            unpack(w,0,middle,i->word);
            Row ids;
            for (size_t j=0;j<back.size();++j) {
                unpack(w,middle,s.cut,back[j]);
                int conflict=s.layer[middle].move[w[middle]].ban[w[middle-1]];
                if (!conflict) conflict=tail.exclude(w);
                Row why=tags[j].no;
                why.push_back(conflict);
                Row cl=s.guard(w,0,middle);
                cl.push_back(-tags[j].var);
                ids.push_back(s.p.add(cl,why));
            }
            exclude.push_back(std::move(ids));
        }
        return -complement.var;
    }

    void lookup(Trail &tr,bool yes,int cut) const {
        const auto &list=yes?back:front;
        Code key=yes?pack(tr.word,middle,cut):pack(tr.word,0,middle);
        size_t k=lower_bound(list.begin(),list.end(),key)-list.begin();
        check(k<list.size() && list[k]==key,"missing exception");
        if (yes) {
            tr.why.push_back(tags[k].yes);
            tr.why.push_back(complement.no[k]);
        } else {
            tr.why.insert(tr.why.end(),exclude[k].begin(),exclude[k].end());
            tr.why.push_back(complement.yes);
        }
    }
};

struct Meet {
    System &s;
    Proof &p;
    Alphabet alphabet;
    Suffix tail;
    Blocks blocks;
    struct Node {
        Selector sel;
        array<int,4> child{};
    };
    vector<Node> nodes{1};
    vector<Exception> exceptions;
    long long pairs=0;

    // A one-sided branch needs no descent. Only the common prefixes
    // of the two signatures are materialized as internal nodes.
    int tree(It a,It b,It c,It d,int i) {
        int index=int(nodes.size());
        nodes.emplace_back();
        if (i==20) {
            nodes[index].child[0]=int(exceptions.size());
            exceptions.emplace_back();
            pairs+=(b-a)*(d-c);
            nodes[index].sel.var=exceptions.back().define(s,tail,a,b,c,d);
            return index;
        }
        array<int,4> test{},child{};
        for (int j=0;j<alphabet.width[i];++j) {
            It x=a, y=c;
            while (a<b && digit(a->key,i)==j) ++a;
            while (c<d && digit(c->key,i)==j) ++c;
            if (y==c) continue;
            test[j]=alphabet.symbol[i][j].test.var;
            if (x==a) continue;
            int k=tree(x,a,y,c,i+1);
            nodes[index].child[j]=k;
            child[j]=nodes[k].sel.var;
        }
        nodes[index].sel.define(p,test,child);
        return index;
    }

    void query(Trail &tr,Code key,int index,int i,bool yes) {
        if (!i) blocks.open(tr,yes);
        const auto &n=nodes[index];
        if (i==20) {
            exceptions[n.child[0]].lookup(tr,yes,s.cut);
            return;
        }
        int j=digit(key,i);
        if (yes) blocks.prove(tr,i,j,true);
        else for (int k=0;k<4;++k) if (k!=j && n.sel.yes[k])
            blocks.prove(tr,i,k,false);
        if (n.child[j]) query(tr,key,n.child[j],i+1,yes);
        int id=yes?n.sel.yes[j]:(n.child[j]?n.sel.no[j]:n.sel.absent);
        check(id!=0,"invalid selector");
        tr.why.push_back(id);
    }

    void enumerate(int t,int dir,Word &w,const Labels &a,vector<Item> &out) {
        bool f=dir>0;
        if (t==(f?middle:middle-1)) {
            out.push_back({encode(a),f?pack(w,0,middle):pack(w,middle,s.cut)});
            return;
        }
        auto &l=s.layer[t];
        for (int m=0;m<18;++m) if (l.mask>>m&1) {
            if (f && t && l.move[m].ban[w[t-1]]) continue;
            if (!f && t+1<s.cut && s.layer[t+1].move[w[t+1]].ban[m]) continue;
            w[t]=m;
            enumerate(t+dir,dir,w,alphabet.step(a,m,f),out);
        }
    }

    Meet(System &s,bool raw):s(s),p(s.p),alphabet(s),tail(s),blocks(s,alphabet,raw) {}
    void run() {
        Word w{};
        vector<Item> front,back;
        enumerate(0,1,w,alphabet.start,front);
        enumerate(s.cut-1,-1,w,alphabet.goal,back);
        sort(front.begin(),front.end());
        sort(back.begin(),back.end());
        // Sparse merge join for suffix test selection only. Both sides
        // are subsequently proved by full action case splits.
        auto start=back.begin();
        for (const auto &x:front) {
            while (start!=back.end() && start->key<x.key) ++start;
            for (auto j=start;j!=back.end() && j->key==x.key;++j) {
                unpack(w,0,middle,x.word);
                unpack(w,middle,s.cut,j->word);
                tail.sample(s.value[0],w,0);
            }
        }
        if (blocks.raw) for (auto &z:tail.nodes) if (z.bit<0) {
            z.needed.clear();
            for (int j=0;j<144;++j) z.needed.push_back(j);
        }
        tail.certify();
        int root=tree(front.begin(),front.end(),back.begin(),back.end(),0);
        cerr<<"front "<<front.size()<<" back "<<back.size()<<" nodes "<<nodes.size()-1
            <<" exceptions "<<exceptions.size()<<" pairs "<<pairs<<" leaves "<<tail.leaves<<'\n';
        p.report("tree");
        int out=nodes[root].sel.var;
        auto future=[&](const Word &word) {
            Labels a=alphabet.goal;
            for (int i=s.cut-1;i>=middle;--i) a=alphabet.step(a,word[i],false);
            Trail tr(s,word,s.cut,middle);
            query(tr,encode(a),root,0,true);
            Row c=s.guard(word,middle,s.cut);
            c.push_back(out);
            return p.add(c,tr.why);
        };
        int positive=s.split(w,s.cut-1,middle-1,-1,middle,s.cut,out,future);
        p.report("future");
        auto past=[&](const Word &word) {
            Labels a=alphabet.start;
            for (int i=0;i<middle;++i) a=alphabet.step(a,word[i],true);
            Trail tr(s,word,0,middle);
            query(tr,encode(a),root,0,false);
            tr.why.push_back(positive);
            return p.add(s.guard(word,0,middle),tr.why);
        };
        s.split(w,0,middle,1,0,middle,0,past);
        p.report("final");
        check(fflush(stdout)==0,"flush failure");
    }
};
} // namespace plan

int main(int argc,char **argv) {
    try {
#ifdef _WIN32
        plan::check(_setmode(_fileno(stdout),_O_BINARY)!=-1,"binary proof output");
#endif
        plan::Proof p;
        bool raw=false;
        for (int i=1;i<argc;++i) {
            std::string_view arg(argv[i]);
            if (arg=="--raw") raw=true;
            else if (arg=="--binary") p.binary=true;
            else plan::check(false,"usage: emit [--raw] [--binary] < input.idx > proof.lrat");
        }
        plan::System s(p);
        plan::Meet meet(s,raw);
        meet.run();
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
