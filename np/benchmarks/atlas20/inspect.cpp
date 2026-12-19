// Two streaming DIMACS passes for explicit signed exact-one coverage.
// The DRAT mode counts the line types of our text-mode solver outputs.
#include "../../native_sat/input.hpp"
#include <iostream>
#include <map>

using namespace atlas;
using U = uint64_t;

static void drat(const char *path) {
    File file(std::fopen(path,"rb"),std::fclose);
    if (!file) throw std::runtime_error(path);
    char buf[65536];
    bool start=true;
    U adds=0, dels=0, empty=0;
    while (size_t n=std::fread(buf,1,sizeof buf,file.get())) {
        for (size_t i=0;i<n;++i) {
            char c=buf[i];
            if (start) {
                if (c=='d') ++dels;
                else if (c=='-' || (c>='0' && c<='9')) { ++adds; empty+=c=='0'; }
                else throw std::runtime_error("unexpected record type");
            }
            if (c=='\0' || (c<0 || c>126)) throw std::runtime_error("expected text");
            start=c=='\n';
        }
    }
    if (!start || std::ferror(file.get())) throw std::runtime_error("truncated record");
    std::cout << "{\"additions\":"<<adds<<",\"deletions\":"<<dels
              <<",\"empty\":"<<empty<<"}\n";
}

static U pair_key(int a, int b) {
    if (a>b) std::swap(a,b);
    return U(uint32_t(a))<<32 | uint32_t(b);
}

static void census(const char *path) {
    Dimacs d(path);
    std::vector<U> exclusions;
    exclusions.reserve(d.clauses);
    std::vector<uint8_t> flags(d.vars+1);
    std::map<int,int> widths;
    int pos=0,neg=0,count=0;
    U literals=0;
    Row row;
    d.read([&](int x){
        if (x) { row.push_back(x); count+=x>0; ++literals; return; }
        ++widths[int(row.size())];
        pos+=count==int(row.size());
        neg+=!count;
        if (row.size()==2) exclusions.push_back(pair_key(-row[0],-row[1]));
        row.clear();
        count=0;
    });
    std::sort(exclusions.begin(),exclusions.end());
    exclusions.erase(std::unique(exclusions.begin(),exclusions.end()),exclusions.end());
    int eo=0,equiv=0,wide=0;
    Dimacs again(path);
    again.read([&](int x){
        if (x) { row.push_back(x); return; }
        wide+=row.size()>512;
        if (row.size()>=2) {
            bool complete=true;
            for (size_t i=1;i<row.size() && complete;++i)
                for (size_t j=0;j<i;++j)
                    if (std::abs(row[i])==std::abs(row[j]) ||
                        !std::binary_search(exclusions.begin(),exclusions.end(),pair_key(row[i],row[j]))) {
                        complete=false;
                        break;
                    }
            if (complete) {
                bool two=row.size()==2;
                if (two) ++equiv; else ++eo;
                for (int v : row) flags[std::abs(v)] |= two?2:1;
            }
        }
        row.clear();
    });
    U eqvars=0,eovars=0;
    for (auto v : flags) { eqvars+=bool(v&2); eovars+=bool(v&1); }
    std::cout << "{\"vars\":"<<d.vars<<",\"clauses\":"<<d.clauses
              <<",\"literals\":"<<literals<<",\"all_positive\":"<<pos
              <<",\"all_negative\":"<<neg<<",\"unique_binary\":"<<exclusions.size()
              <<",\"eo_rows\":"<<eo<<",\"eo_vars\":"<<eovars
              <<",\"binary_eo_rows\":"<<equiv<<",\"binary_eo_vars\":"<<eqvars
              <<",\"over_512\":"<<wide<<",\"widths\":{";
    bool first=true;
    for (auto [w,f] : widths) {
        if (!first) std::cout<<',';
        first=false;
        std::cout<<'"'<<w<<"\":"<<f;
    }
    std::cout<<"}}\n";
}

int main(int argc, char **argv) {
    if (argc!=3) return 1;
    if (std::string(argv[1])=="drat") drat(argv[2]);
    else if (std::string(argv[1])=="cnf") census(argv[2]);
    else return 1;
}
