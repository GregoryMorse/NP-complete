// Streaming residual builder. Input units must be independently checked.
// Kept clauses precede shortened clauses so LRAT input IDs map monotonically.
#include "../../native_sat/input.hpp"
#include <charconv>
#include <fstream>
#include <iostream>
#include <sstream>

namespace {
void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid unit prefix or residual write error");
}
struct Output {
    FILE *f;
    std::array<char,65536> buf;
    size_t pos=0;
    void flush() {
        require(std::fwrite(buf.data(),1,pos,f)==pos);
        pos=0;
    }
    void literal(int x) {
        if (pos+16>=buf.size()) flush();
        auto p=std::to_chars(buf.data()+pos,buf.data()+buf.size(),x);
        require(p.ec==std::errc{});
        pos=size_t(p.ptr-buf.data());
        buf[pos++]=x?' ':'\n';
    }
};
}

int main(int argc,char **argv) {
    try {
        if (argc!=4) throw std::runtime_error("usage: support-reduce IN.cnf UNITS.lrat NEW.cnf");
        atlas::Dimacs src(argv[1]);
        std::vector<int> fixed(src.vars+1);
        std::ifstream prefix(argv[2]);
        std::string line;
        int64_t next=src.clauses;
        while (std::getline(prefix,line)) {
            int id, l, end, hint;
            std::istringstream row(line);
            require(bool(row>>id>>l>>end>>hint) && id==++next && !end && l &&
                    l>=-src.vars && l<=src.vars && hint>0 && hint<id);
            int &v=fixed[std::abs(l)];
            require(!v || v==l);
            v=l;
        }
        require(prefix.eof() && next>src.clauses);
        atlas::File f(std::fopen(argv[3],"wbx"),std::fclose);
        require(bool(f));
        Output out{f.get(),{}};
        require(std::fprintf(f.get(),"p cnf %d %10d\n",src.vars,0)>0);
        int kept=0, shortened=0;
        atlas::Row literals;
        auto pass=[&](atlas::Dimacs &in,bool tail){
            bool hit=false, touched=false;
            in.read([&](int l){
                if (l) {
                    int v=fixed[std::abs(l)];
                    if (v==l) hit=true;
                    else if (v) touched=true;
                    else literals.push_back(l);
                    return;
                }
                if (!hit && !tail) (touched?shortened:kept)++;
                if (!hit && touched==tail) {
                    for (int x:literals) out.literal(x);
                    out.literal(0);
                }
                hit=touched=false;
                literals.clear();
            });
        };
        pass(src,false);
        if (shortened) {
            atlas::Dimacs reread(argv[1]);
            pass(reread,true);
        }
        out.flush();
        require(!std::fseek(f.get(),0,SEEK_SET));
        require(std::fprintf(f.get(),"p cnf %d %10d\n",src.vars,kept+shortened)>0);
        require(!std::fclose(f.release()));
        std::cout<<"{\"unchanged\":"<<kept<<",\"shortened\":"<<shortened
                 <<",\"satisfied\":"<<src.clauses-kept-shortened<<"}\n";
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
