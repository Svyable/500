// Independent exact search, not part of the Lean dependency closure.
// For each third-class suffix y, every pair of old words that does not
// triffer with y must be assigned opposite first symbols.
// A proper binary colouring is exactly a choice of one orientation per
// bipartite connected component. We enumerate only 13/14 splits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Word = std::array<int,9>;
using Mask = uint32_t;
constexpr int N = 19683;
constexpr Mask FULL = (Mask(1)<<27)-1;

static std::vector<Word> words(N);
static void require(bool b, const char* msg) {
    if (!b) throw std::runtime_error(msg);
}
static int pop(Mask x) { return __builtin_popcount(x); }
static int first(Mask x) { return __builtin_ctz(x); }
static bool triffers(int a,int b,int c) {
    for (int k=0;k<9;++k) {
        int x=words[a][k], y=words[b][k], z=words[c][k];
        if (x!=y && x!=z && y!=z) return true;
    }
    return false;
}
int main(int argc,char**argv) {
    require(argc==2,"usage: graph_replay cores.txt");
    for(int i=0;i<N;++i) {
        int t=i;
        for(int j=0;j<9;++j) { words[i][j]=t%3; t/=3; }
    }
    std::ifstream in(argv[1]);
    require(bool(in),"cannot open input");
    const int expectedMax[11]={2,9,3,4,2,4,4,3,9,9,9};
    const uint64_t expectedPairs[11]={116478,63894,50148,47058,42910,
        164214,57795,54708,93339,89076,114588};
    for(int k=0;k<11;++k) {
        std::array<int,27> core{};
        for(auto& x:core) {
            require(bool(in>>x),"missing core word");
            require(x>=0 && x<N,"core word out of range");
        }
        for(int i=0;i<27;++i) for(int j=i+1;j<27;++j)
            for(int l=j+1;l<27;++l)
                require(triffers(core[i],core[j],core[l]),"bad donor triple");
        // Exact counts, capped at 255 (the target is only 13).
        std::vector<uint8_t> count(size_t(1)<<27,0);
        std::vector<std::vector<std::pair<Mask,Mask>>> allComponents(N);
        std::vector<int> candidateWords;
        std::vector<Mask> splits;
        uint64_t pairs=0;
        int maximum=0, bipartite=0;
        for(int y=0;y<N;++y) {
            std::array<Mask,27> adj{};
            for(int i=0;i<27;++i) for(int j=i+1;j<27;++j)
                if(!triffers(core[i],core[j],y)) {
                    adj[i]|=Mask(1)<<j; adj[j]|=Mask(1)<<i;
                }
            std::vector<std::pair<Mask,Mask>> components;
            Mask todo=FULL;
            bool bad=false;
            while(todo && !bad) {
                Mask cur=Mask(1)<<first(todo), a=cur, b=0;
                todo^=cur;
                bool side=false;
                while(cur) {
                    Mask next=0;
                    while(cur) {
                        next|=adj[first(cur)]; cur&=cur-1;
                    }
                    if(next & (side?b:a)) { bad=true; break; }
                    next&=~(a|b);
                    if(side) a|=next; else b|=next;
                    todo&=~next;
                    cur=next; side=!side;
                }
                components.emplace_back(a,b);
            }
            if(bad) continue;
            ++bipartite;
            std::sort(components.begin(),components.end(),[](auto a,auto b){
                return pop(a.first|a.second)>pop(b.first|b.second);
            });
            allComponents[y]=components;
            candidateWords.push_back(y);
            std::vector<int> mn(components.size()+1),mx(components.size()+1);
            for(int i=int(components.size())-1;i>=0;--i) {
                int a=pop(components[i].first), b=pop(components[i].second);
                mn[i]=mn[i+1]+std::min(a,b);
                mx[i]=mx[i+1]+std::max(a,b);
            }
            auto enumerate=[&](auto&& self,size_t i,Mask mask,int n)->void {
                if(n+mn[i]>13 || n+mx[i]<13) return;
                if(i==components.size()) {
                    require(n==13 && pop(mask)==13,"bad orientation");
                    ++pairs;
                    auto& v=count[mask];
                    if(v<255) ++v;
                    if(v==3) splits.push_back(mask);
                    maximum=std::max(maximum,int(v));
                    return;
                }
                auto [a,b]=components[i];
                self(self,i+1,mask|a,n+pop(a));
                self(self,i+1,mask|b,n+pop(b));
            };
            enumerate(enumerate,0,0,0);
        }
        require(maximum==expectedMax[k],"unexpected candidate maximum");
        require(pairs==expectedPairs[k],"unexpected incidence count");
        require(maximum<13,"40-word extension not excluded");
        // Any extension by three words must be a triangle in this graph:
        // y,z are adjacent only when every old suffix triffers with y,z.
        const size_t expectedSplits[11]={0,906,24,96,0,648,294,204,1809,1836,3753};
        require(splits.size()==expectedSplits[k],"unexpected three-candidate split count");
        std::array<std::array<Mask,3>,9> masks{};
        for(int i=0;i<27;++i) for(int j=0;j<9;++j)
            masks[j][words[core[i]][j]]|=Mask(1)<<i;
        auto compatible=[&](int y,int z) {
            Mask seen=0;
            for(int j=0;j<9;++j)
                if(words[y][j]!=words[z][j])
                    seen|=masks[j][3-words[y][j]-words[z][j]];
            return seen==FULL;
        };
        for(Mask M:splits) {
            std::vector<int> ys;
            for(int y:candidateWords) {
                bool ok=true;
                for(auto [a,b]:allComponents[y]) {
                    if(!(((M&a)==a && (M&b)==0) ||
                         ((M&b)==b && (M&a)==0))) { ok=false; break; }
                }
                if(ok) ys.push_back(y);
            }
            require(ys.size()==count[M],"candidate reconstruction mismatch");
            const size_t m=ys.size();
            std::vector<std::vector<bool>> edge(m,std::vector<bool>(m,false));
            for(size_t i=0;i<m;++i) for(size_t j=i+1;j<m;++j)
                edge[i][j]=compatible(ys[i],ys[j]);
            for(size_t i=0;i<m;++i) for(size_t j=i+1;j<m;++j)
                for(size_t l=j+1;l<m;++l)
                    require(!(edge[i][j]&&edge[i][l]&&edge[j][l]),
                            "three compatible added words found");
        }
        std::cout<<"core "<<k+1<<": "<<bipartite<<" bipartite graphs, "
                 <<pairs<<" (suffix, split) incidences; maximum "
                 <<maximum<<" third-class candidates; "
                 <<splits.size()<<" triangle-free candidate graphs\n";
    }
    int extra;
    require(!(in>>extra),"unexpected input");
    std::cout<<"All eleven balanced-core lifts have at most two compatible additions.\n";
}
