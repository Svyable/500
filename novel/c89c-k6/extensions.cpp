// Count ordered completions of an anchored square or rectangle.
// Layout: u in low 3 bits, v in the F basis, w in the top 3 bits.
// Return 0 for hard blue, 1 for hard red, and 2 for a split edge.
#include <iostream>
#include <vector>
#include <stdexcept>
#include <utility>

int edge(int p,int q) {
    const int u=(p^q)&7, v=((p^q)>>3)&15, w=(p^q)>>7;
    const int k=__builtin_popcount(v), Q=(k==1 || k==2);
    if (w) return Q^__builtin_parity(u&w);
    return k==1 ? 2 : Q;
}

// For blue, count choices of both extra split bits given a compatible
// assignment on the rectangle, with the soft probability set to one.
// For red, a compatible completion has only hard additional edges.
int count(int a,int b,int c,int d,int color) {
    std::vector<std::pair<int,bool>> cand;
    for (int x=0;x<1024;++x) {
        bool linked=false, ok=true;
        for (int i : {a,b,c,d}) {
            int t=edge(i,x);
            if (t==1-color) { ok=false; break; }
            linked |= t==2;
        }
        if (ok) cand.emplace_back(x,linked);
    }
    int n=0;
    for (auto [x,s]:cand) for (auto [y,t]:cand) {
        int e=edge(x,y);
        if (e==1-color) continue;
        if (color && (s||t||e==2)) throw std::logic_error("unexpected soft red extension");
        n += s&&t ? 1 : s||t||e==2 ? 2 : 4;
    }
    return n;
}

int main() {
    int blue=0,red=0;
    // Translation sets the first u,v,w to zero. Coordinates are permutable.
    for(int a=0;a<8;++a) for(int b=0;b<8;++b) for(int c=0;c<8;++c) {
        { // Independent parity choices can fail even on repeated labels.
            int v=count(0,a,8+b,8+c,0);
            int r = (a==0), s = (b==c);
            if(v!=256*(29+90*((a^b^c)==0)+90*(r+s)+192*r*s)) throw std::logic_error("blue");
            ++blue;
        }
        int v=count(0,8+a,16+b,24+c,1);
        if(v!=256*((a^b^c)==0 ? 0 : 28)) throw std::logic_error("red");
        ++red;
    }
    std::cout << "Blue anchors " << blue << ", red anchors " << red << '\n';
}
