// Independent integer evaluation of the six-index tensor in Tensor.lean.
// Build with c++ -std=c++17 -O3 tensor.cpp. No input or tables required.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using Row = std::array<int,6>;
using Table = std::array<int64_t,46656>;
Row perm[720], board[6];
int ps[720], used[6];
Table normalized, actual;
int64_t leaves;

int sign(const Row& a) {
    int s=1;
    for(int i=0;i<6;i++) for(int j=0;j<i;j++) if(a[j]>a[i]) s=-s;
    return s;
}
int idx(int x,int y,int z,int a,int b,int c) {
    return ((((x*6+y)*6+z)*6+a)*6+b)*6+c;
}
void emit(int s) {
    int missing[3]={};
    for(int j=0;j<6;j++) {
        Row q;
        for(int i=0;i<6;i++) q[i]=board[i][j];
        if(j<3) {
            missing[j]=__builtin_ctz(63 ^ used[j]);
            q[j]=missing[j];
        }
        s*=sign(q);
    }
    normalized[idx(board[0][0],board[1][1],board[2][2],
                   missing[0],missing[1],missing[2])]+=s;
    ++leaves;
}
// Fix row 3 to the identity, fill the two complete rows next, then
// the three punctured rows. q is forced at every accepted leaf.
constexpr int order[6]={3,4,5,0,1,2};
void search(int depth,int s) {
    if(depth==6) { emit(s); return; }
    int i=order[depth];
    for(int r=0;r<(depth==0 ? 1 : 720);r++) {
        auto &p=perm[r];
        bool ok=true;
        for(int j=0;j<6;j++) {
            if(i==j && j<3) continue;
            if(used[j] & (1<<p[j])) { ok=false; break; }
        }
        if(!ok) continue;
        board[i]=p;
        for(int j=0;j<6;j++) if(i!=j || j>=3) used[j]^=1<<p[j];
        search(depth+1,s*ps[r]);
        for(int j=0;j<6;j++) if(i!=j || j>=3) used[j]^=1<<p[j];
    }
}
int main() {
    int n=0;
    Row p={0,1,2,3,4,5};
    do { perm[n]=p; ps[n++]=sign(p); } while(std::next_permutation(p.begin(),p.end()));
    if(n!=720) return 2;
    search(0,1);
    // Reinstating the removed symbols multiplies the sign by sign(p)^12.
    for(int i=0;i<46656;i++) if(normalized[i]) {
        for(auto &r:perm) {
            int j=0;
            for(int d=7776;d;d/=6) j=6*j+r[(i/d)%6];
            actual[j]+=normalized[i];
        }
    }
    int support=0, residues=0;
    for(int x=0;x<6;x++) for(int y=0;y<6;y++) for(int z=0;z<6;z++)
    for(int a=0;a<6;a++) for(int b=0;b<6;b++) for(int c=0;c<6;c++) {
        int i=idx(x,y,z,a,b,c);
        auto d=[&](int u,int v,int w){return int(a==u && b==v && c==w);};
        int t=d(y,x,z)+d(x,z,y)+d(z,y,x);
        int u=d(y,z,x)+d(z,x,y);
        // Check the integer coefficients, including collisions of labels.
        int64_t target=829440LL*d(x,y,z)
                      +165888LL*(t+u);
        if(actual[i]!=target || (actual[i]-3*(t+u))%5) {
            std::cerr<<"Mismatch "<<i<<": "<<actual[i]<<" vs "<<target<<"\n";
            return 1;
        }
        support+=actual[i]!=0;
        residues+=actual[i]%5!=0;
    }
    std::cout<<"normalized leaves "<<leaves<<", support "<<support
             <<", nonzero mod 5 "<<residues<<"\n"
             <<"identity "<<actual[idx(0,1,2,0,1,2)]<<", swap "<<actual[idx(0,1,2,1,0,2)]
             <<", cycle "<<actual[idx(0,1,2,1,2,0)]<<"\n"
             <<"PASS all 46656 entries\n";
}
