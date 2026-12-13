// Second evaluation. Fix the two triples first, restore the last three
// rows using memoized signed perfect matching counts. No fixed input row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Key=std::uint64_t;
using Triple=std::array<int,3>;
struct Match { Key cells, below; int sign; };
std::vector<Match> rows;
std::unordered_map<Key,std::int64_t> memo;
constexpr Key full=(Key(1)<<36)-1;
Key cell(int j,int x) { return Key(1)<<(6*j+x); }

// Each 6-bit digit gives the symbols still available in a column.
// Picking x crosses precisely those remaining symbols smaller than x.
std::int64_t extend(Key free,int r,const Triple& a,const Triple& b) {
    if(!free) return 1;
    if(r>=3) {
        auto it=memo.find(free);
        if(it!=memo.end()) return it->second;
    }
    std::int64_t total=0;
    for(auto m:rows) {
        if(r<3) {
            Key marked=cell(r,a[r]);
            if(!(m.cells & marked)) continue;
            m.cells^=marked ^ cell(r,b[r]);
            m.below^=(marked-cell(r,0)) ^ (cell(r,b[r])-cell(r,0));
        }
        if((free & m.cells)!=m.cells) continue;
        int s=__builtin_parityll(free & m.below) ? -m.sign : m.sign;
        total+=s*extend(free ^ m.cells,r+1,a,b);
    }
    if(r>=3) memo.emplace(free,total);
    return total;
}

int main() {
    std::array<int,6> p{0,1,2,3,4,5};
    do {
        Match m{0,0,1};
        for(int j=0;j<6;j++) {
            m.cells|=cell(j,p[j]);
            m.below|=cell(j,p[j])-cell(j,0);
        }
        // Use cycle parity for the row sign.
        int seen=0;
        for(int i=0;i<6;i++) if(!(seen>>i & 1)) {
            m.sign=-m.sign;
            for(int x=i;!(seen>>x & 1);x=p[x]) seen|=1<<x;
        }
        rows.push_back(m);
    } while(std::next_permutation(p.begin(),p.end()));
    // Imbalance of any symbol makes a completion impossible. For balanced
    // marks, relabel by order of first occurrence in the row triple.
    int cases=0;
    for(Triple a: {Triple{0,0,0},Triple{0,0,1},Triple{0,1,0},Triple{0,1,1},Triple{0,1,2}}) {
        auto b=a;
        std::sort(b.begin(),b.end());
        do {
            auto got=extend(full,0,a,b);
            int expected=829440*(a==b);
            Triple t{0,1,2};
            while(std::next_permutation(t.begin(),t.end()))
                if(Triple{a[t[0]],a[t[1]],a[t[2]]}==b) expected+=165888;
            if(got!=expected) {
                std::cerr<<"Matching count "<<got<<" differs from "<<expected<<'\n';
                return 1;
            }
            ++cases;
        } while(std::next_permutation(b.begin(),b.end()));
    }
    std::cout<<"Matching DP verified "<<cases<<" balanced orbits, "<<memo.size()<<" states\n";
    return cases!=16;
}
