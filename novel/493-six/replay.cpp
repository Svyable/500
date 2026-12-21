// Independent integer replay. Partition full histories by next visible mask.
// No quotient, policy restrictions or use of the identity of a hidden row.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

template<int N> struct Replay {
    using Scores = array<uint64_t, 1<<N>;
    vector<uint64_t> worlds;
    Scores solve(size_t lo, size_t hi, int k) const {
        Scores total{};
        while (lo < hi) {
            auto x = (worlds[lo] >> (8*k)) & 255;
            auto end = lo+1;
            while (end < hi && ((worlds[end] >> (8*k)) & 255) == x) ++end;
            if (!k) {
                for (unsigned u=0; u<total.size(); ++u)
                    if (x & ~u) total[u] += end-lo;
            } else {
                auto tail = solve(lo,end,k-1);
                for (unsigned u=0; u<total.size(); ++u) {
                    auto best = tail[u];
                    for (unsigned y=x & ~u; y; y &= y-1)
                        best = max(best, end-lo + tail[u|(y & -y)]);
                    total[u] += best;
                }
            }
            lo=end;
        }
        return total;
    }
    void check(array<unsigned,N> graph, uint64_t expected) {
        array<unsigned,N> p{}, rows{};
        size_t fact=1;
        for (int i=0;i<N;++i) {
            p[i]=1u<<i;
            assert(graph[i]&p[i]);
            fact*=i+1;
        }
        uint64_t result=0;
        size_t count=0;
        for(unsigned first=1;first<(1u<<N);++first) {
            worlds.clear();
            do {
                rows.fill(0);
                for(int i=0;i<N;++i)
                    for(int j=0;j<N;++j)
                        if(graph[i]&(1u<<j)) rows[i]|=p[j];
                auto it=find(rows.begin(),rows.end(),first);
                if(it==rows.end()) continue;
                iter_swap(it,rows.begin());
                sort(rows.begin()+1,rows.end());

                do {
                    uint64_t w=0;
                    for(auto x:rows) w=(w<<8)|x;
                    worlds.push_back(w);
                } while(next_permutation(rows.begin()+1,rows.end()));
            } while(next_permutation(p.begin(),p.end()));
            count+=worlds.size();
            sort(worlds.begin(),worlds.end());
            result+=solve(0,worlds.size(),N-1)[0];
        }
        assert(count==fact*fact);
        cout << N << " " << result << "/" << N*count << endl;
        assert(result==expected);
    }
};

int main() {
    Replay<3>().check({1,3,7},90);
    Replay<6>().check({1,3,5,10,31,63},2536938);
    Replay<7>().check({1,3,5,10,23,45,127},144553751);
}
