// Quadratic coefficients for four symmetric endpoint tables. See TwoLabels.md.
// C++17. See README.md for the orbit and parity reductions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>

using Tuple = std::array<int, 6>;
using Count = std::uint64_t;
struct Edge { int i, j; };

int parity(unsigned x) {
    return __builtin_parity(x);
}

int Q(int v) {
    return ((v & 3) != 0) ^ ((v & 12) == 8);
}

// Return -1 outside the four soft directions.
int phase(int v, int d) {
    switch (d) {
        case 1:  return (v >> 1) & 1;
        case 3:  return 0;
        case 6:  return parity(v & 14);
        case 14: return parity(v & 6);
        default: return -1;
    }
}

std::map<Tuple, int> representatives() {
    std::map<Tuple, int> reps;
    for (int m = 0; m < 32768; ++m) {
        Tuple a{};
        for (int i = 1; i < 6; ++i) a[i] = (m >> (3*(i-1))) & 7;
        Tuple best = a;
        std::sort(best.begin(), best.end());
        for (int x = 1; x < 8; ++x)
        for (int y = 1; y < 8; ++y) if (x != y)
        for (int z = 1; z < 8; ++z) if (z != x && z != y && z != (x^y)) {
            Tuple b{};
            for (int i = 1; i < 6; ++i)
                b[i] = (a[i]&1 ? x : 0) ^ (a[i]&2 ? y : 0) ^ (a[i]&4 ? z : 0);
            std::sort(b.begin(), b.end());
            best = std::min(best, b);
        }
        ++reps[best];
    }
    if (reps.size() != 26) throw std::logic_error("bad orbit count");
    return reps;
}

int main() {
    Count tuples = 0;
    long long H[2][10][2][6]{};

    for (auto [w, mult] : representatives()) {
        Edge same[15], diff[15];
        int s = 0, t = 0;
        unsigned pivot[18]{}, tag[18]{}, tests[15]{};
        int ntests = 0;

        // Eliminate the equations for the u labels. Each dependency
        // supplies one parity check on the t-bit right hand side.
        for (int j = 1; j < 6; ++j) for (int i = 0; i < j; ++i) {
            int d = w[i] ^ w[j];
            if (!d) {
                same[s++] = {i,j};
                continue;
            }
            unsigned row = (d << (3*i)) | (d << (3*j));
            unsigned rhs = 1u << t;
            diff[t++] = {i,j};
            while (row) {
                int p = __builtin_ctz(row);
                if (!pivot[p]) {
                    pivot[p] = row;
                    tag[p] = rhs;
                    break;
                }
                row ^= pivot[p];
                rhs ^= tag[p];
            }
            if (!row) tests[ntests++] = rhs;
        }
        // Mark two soft positions. Average permutations of the
        // three nonzero Walsh frequencies a,b,a+b via GL(3).
        using Vec=std::array<long long,6>;
        std::map<int,Vec> weights[15][15];
        for(int i=0;i<s;i++)for(int j=0;j<i;j++){
          auto [x,y]=same[i];auto [z,r]=same[j];
          for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(b!=a){
           auto add=[&](int l,int h,int p,int q,int k,int m){
            unsigned row=(l<<(3*x))^(h<<(3*y))^(p<<(3*z))^(q<<(3*r)), sig=0;
            // Outside the row space the character averages to zero.
            // Otherwise sig gives the forced sign on the affine solution space.
            while(row){int n=__builtin_ctz(row);if(!pivot[n])return;
              row^=pivot[n];sig^=tag[n];}
            weights[i][j][sig][k]+=m;
           };
           add(a,a,a,a,0,4);
           add(a,a,b,b,5,4);
           for(int u:{0,a^b})for(int v:{0,a^b}) {
             add(u,u^a^b,v,v^a^b,1,1);
             add(u^a,u^b,v^a,v^b,2,1);
             add(u,u^a^b,v^a,v^b,3,1);
             add(u^a,u^b,v,v^a^b,3,1);
             int c=1; while(c==a||c==b||c==(a^b))++c;
             for(;c<8;c++)if(c!=a&&c!=b&&c!=(a^b))add(u^a,u^b,v^c,v^c^a^b,4,1);
           }
          }
        }
        bool ok[32768];
        for (int b = 0; b < (1 << t); ++b) {
            ok[b] = true;
            for (int j = 0; j < ntests; ++j)
                if (parity(b & tests[j])) ok[b] = false;
        }
        const Count scale = Count(mult) << (15 - t + ntests);
        tuples += Count(mult) << 40;

        // Fix v0=0. A simultaneous translation of the v labels can
        // be compensated by a linear correction to the split bits.
        for (int m = 0; m < (1 << 20); ++m) {
            const Tuple v{0,m&15,(m>>4)&15,(m>>8)&15,(m>>12)&15,m>>16};
            int dir[15],id[15],mask[15], sign[15], soft = 0, colors = 3;
            for (int j = 0; j < s; ++j) {
                auto [a,b] = same[j];
                int d = v[a] ^ v[b], z = phase(v[a], d);
                if (z < 0) colors &= 1 << Q(d);
                else {
                    dir[soft]=d; id[soft]=j; mask[soft] = (1 << a) | (1 << b);
                    sign[soft++] = z;
                }
            }
            if (!colors) continue;
            unsigned rhs = 0;
            for (int j = 0; j < t; ++j) {
                auto [a,b] = diff[j];
                rhs |= Q(v[a] ^ v[b]) << j;
            }
            if (!ok[rhs]) colors &= 2;
            if (!ok[rhs ^ ((1u << t)-1)]) colors &= 1;
            if (!colors) continue;
            if(soft<2)continue;
            Vec vals[2][15][15]{};
            for(int i=0;i<soft;i++)for(int j=0;j<i;j++)
             for(auto &[sig,V]:weights[id[i]][id[j]])for(int c=0;c<2;c++){
              int f=parity(sig&(c?~rhs:rhs))?-1:1;
              for(int k=0;k<6;k++)vals[c][i][j][k]+=f*V[k];
             }
            for(int bits=0;bits<64;bits+=2){
              int h[15],n=0;
              for(int i=0;i<soft;i++)if(sign[i]^parity(bits&mask[i]))h[n++]=i;
              for(int c=0;c<2;c++)if((colors>>c&1)&&(c||n==soft)){
               if(n>9) throw std::logic_error("unexpected degree");
               for(int i=0;i<n;i++) for(int j=0;j<i;j++){
                 int x=h[i],y=h[j],different=(dir[x]!=dir[y]);
                 for(int k=0;k<6;k++)
                   H[c][n][different][k]+=vals[c][x][y][k]*(long long)scale;
               }
              }
            }
        }
    }
    if (tuples != (Count(1) << 55)) throw std::logic_error("bad total");
    // Per color and degree, same then different directions.
    for(int c=0;c<2;c++)for(int n=2;n<=9;n++){
     std::cout<<c<<" "<<n;for(auto &row:H[c][n])for(auto a:row)std::cout<<" "<<a;std::cout<<"\n";}
}
