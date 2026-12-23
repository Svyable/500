// Recount the Parmar sign-split K6 graphon for every soft weight q.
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
    static Count hist[2][65536]{}; // blue, red
    Count tuples = 0, redStar = 0, repeatBias = 0;
    std::map<int,Count> cycles[2], groups[2];
    std::array<Count,10> raw[2]{};
    for (auto [w, mult] : representatives()) {
        Edge same[15], diff[15];
        bool layers[8]{};
        for (int i : w) layers[i]=true;
        const int layerCount=std::count(layers,layers+8,true);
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
            int pos[15], layer[15], code[15], weight[15], mask[15], sign[15], soft = 0, colors = 3;
            for (int j = 0; j < s; ++j) {
                auto [a,b] = same[j];
                int d = v[a] ^ v[b], z = phase(v[a], d);
                if (z < 0) colors &= 1 << Q(d);
                else {
                    pos[soft] = j; layer[soft] = w[a];
                    code[soft] = 16*std::min(v[a],v[b])+std::max(v[a],v[b]);
                    mask[soft] = (1 << a) | (1 << b);
                    weight[soft] = d==1?1:d==3?16:d==6?256:4096; sign[soft++] = z;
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
            // Count unsplit terms and the cyclic soft components, before
            // averaging the split bits. The sorted degree list identifies
            // the component type once a four-cycle is present.
            bool square = false;
            for(int i=0;i<soft;i++) for(int j=0;j<i;j++)
                for(int k=0;k<j;k++) for(int l=0;l<k;l++)
                    if(!(mask[i]^mask[j]^mask[k]^mask[l])) square = true;
            int key=0;
            if(square) {
                int deg[6]{};
                for(int j=0;j<soft;j++) for(int i=0;i<6;i++)
                    deg[i]+=(mask[j]>>i)&1;
                std::sort(deg,deg+6);
                for(int n:deg) key=10*key+n;
            }
            for(int c=0;c<2;c++) if((colors>>c)&1) {
                raw[c].at(soft)+=32*scale;
                if(square) cycles[c][key]+=32*scale;
            }
            if (!soft) {
                for (int c = 0; c < 2; ++c)
                    if ((colors >> c) & 1) hist[c][0] += 32 * scale;
                continue;
            }
            for (int bits = 0; bits < 64; bits += 2) {
                int active[15], k = 0, hit=0, first=-1;
                int freq[8]{}, ids[8]{};
                bool mixed=false, parallel=true, adjacent=false;
                for (int j = 0; j < soft; ++j) {
                    if (!(sign[j] ^ parity(bits & mask[j]))) continue;
                    active[hit++] = j; k+=weight[j];
                    int wj=layer[j], a=code[j]/16, b=code[j]%16;
                    if (first<0) first=weight[j];
                    if (weight[j]!=first) parallel=false;
                    if (freq[wj] && ids[wj]!=code[j]) {
                        mixed=true;
                        int c=ids[wj]/16, d=ids[wj]%16;
                        adjacent |= (a==c || a==d || b==c || b==d);
                    }
                    ids[wj]=code[j];
                    ++freq[wj];
                }
                if (!hit) { if (colors&2) hist[1][0]+=scale; continue; }
                std::sort(freq,freq+8);
                int pattern=0;
                for (int n:freq) if (n) pattern=10*pattern+n;
                if (freq[6] && (!parallel || mixed))
                    throw std::logic_error("cross-layer geometry");
                if (layerCount<3 && (pattern==11 || pattern==12) &&
                    ((colors&2) || ((colors&1) && hit==soft)))
                    throw std::logic_error("missing third layer");
                if (colors&2) {
                    if (pattern==2 && !adjacent) throw std::logic_error("red wedge");
                    if (pattern==3) {
                        int degree[6]{};
                        for (int z=0; z<3; ++z) {
                            auto [a,b]=same[pos[active[z]]];
                            ++degree[a]; ++degree[b];
                        }
                        if (*std::max_element(degree,degree+6)==3) redStar+=scale;
                    }
                    groups[1][pattern]+=scale;
                }
                if ((colors&1) && hit==soft) {
                    groups[0][mixed?-pattern:pattern]+=scale;
                    if (pattern==2 && !mixed) {
                        // Two copies of one cube edge. The two leaf u labels
                        // agree in exactly the projections forced by other layers.
                        int leaves=mask[active[0]]^mask[active[1]];
                        if (__builtin_popcount(leaves)!=2)
                            throw std::logic_error("repeated pair");
                        int x=__builtin_ctz(leaves);
                        int y=__builtin_ctz(leaves^(1<<x));
                        if (v[x]!=v[y]) throw std::logic_error("leaf labels");
                        for (int l=1; l<8; ++l) {
                            unsigned row=(l<<(3*x))^(l<<(3*y)), tagSum=0;
                            while (row) {
                                int i=__builtin_ctz(row);
                                if (!pivot[i]) break;
                                row^=pivot[i];
                                tagSum^=tag[i];
                            }
                            if (!row) {
                                if (parity(tagSum&rhs)) throw std::logic_error("leaf sign");
                                repeatBias+=scale;
                            }
                        }
                    }
                }
                if (colors & 2) hist[1][k] += scale;
                if ((colors & 1) && hit == soft) hist[0][k] += scale;
            }
        }
    }
    if (repeatBias!=158104289280 || redStar!=4624220160)
        throw std::logic_error("joint counts");
    // Sorted nonempty layer sizes. Negative blue keys mark distinct
    // fractional edges inside one layer.
    if (groups[1]!=std::map<int,Count>{{1,321878753280},{2,60445163520},
        {3,11560550400},{4,165150720},{11,13377208320},{111,165150720}} ||
        groups[0]!=std::map<int,Count>{{1,321336115200},{2,41964011520},
        {3,1604321280},{4,1246494720},{5,786432},{6,86507520},{8,1966080},
        {9,1310720},{-2,2312110080},{-3,660602880},{-4,78643200},{-5,23592960},
        {11,13872660480},{12,1981808640},{13,55050240},{14,41287680},
        {22,82575360},{111,165150720}}) throw std::logic_error("edge groups");
    if (cycles[0]!=std::map<int,Count>{{2222,9625927680},{112222,1038090240},
        {22233,1384120320},{222244,62914560},{333333,41943040}} ||
        cycles[1]!=std::map<int,Count>{{2222,13872660480}})
        throw std::logic_error("cyclic counts");
    if (raw[0]!=std::array<Count,10>{568560975872,642672230400,232595128320,
        35295068160,13778288640,1063256064,1384120320,0,62914560,41943040} ||
        raw[1]!=std::array<Count,10>{458458398720,362010378240,241780654080,
        33030144000,16515072000}) throw std::logic_error("unsplit counts");
    if (tuples != (Count(1) << 55)) throw std::logic_error("bad total");
    for (int c = 0; c < 2; ++c)
        for (int k = 0; k < 65536; ++k)
            if(hist[c][k]) std::cout << c << ' ' << k << ' ' << hist[c][k] << '\n';
}
