// Exact box filter for eleven points. No symmetry reduction.
// Compile: c++ -O3 -std=c++17 tubes.cpp -o tubes
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std;
#ifndef SCALE
#define SCALE 2
#endif
#ifndef RADIUS
#define RADIUS 1
#endif
constexpr int scale=SCALE, W=6*scale, H=9*scale, N=(W+1)*(H+1);
static_assert(scale==1 || scale==2);
static_assert(RADIUS==1 || RADIUS==0);
constexpr int words=(N+63)/64;
#ifdef WIDE
// Half-width 1/45 in both projections. If two points choose the same
// center their sup distance is <= 2/45, contradicting unit_square_separation.
static_assert(RADIUS==1);
constexpr int unit=960, rx=128*scale, ry=192*scale;
static_assert(40*rx<W*unit && 40*ry<H*unit);
constexpr uint64_t limit=1000000000;
#else
constexpr int unit=640, rx=32*scale*RADIUS, ry=2*rx;
constexpr uint64_t limit=1000000;
#endif
static_assert(3LL*W*H*unit*unit < INT32_MAX);
constexpr int target=4*scale*scale*unit*unit;
#ifndef WIDE
// A repeated center would give |det| <= 2*rx*H*unit+2*ry*W*unit.
static_assert(2*rx*H*unit+2*ry*W*unit < target);
#endif
struct Box { int xl,xh,yl,yh; };
Box box[N];
struct Mask { uint64_t bits[words]; };
Mask allowed[N][N];
array<int,11> selected;
uint64_t nodes[11],hits;
bool possible(Box a,Box b,Box c) {
    // For fixed x, a linear objective in the three y's. Its extreme
    // values are attained at endpoints, and likewise for x.
    for(int x:{a.xl,a.xh}) for(int y:{b.xl,b.xh}) for(int z:{c.xl,c.xh}){
        int al=(z-y)*a.yl, ah=(z-y)*a.yh;
        int bl=(x-z)*b.yl, bh=(x-z)*b.yh;
        int cl=(y-x)*c.yl, ch=(y-x)*c.yh;
        if(max(al,ah)+max(bl,bh)+max(cl,ch)>=target ||
           min(al,ah)+min(bl,bh)+min(cl,ch)<=-target)return true;
    }
    return false;
}
// Refine a whole placement. Each split covers both closed halves.
// A failed triple is enough to reject the entire product of boxes.
using Placement = array<Box,11>;
uint64_t visited,kept;
bool viable(const Placement &p, int i) {
    for(int j=0;j<11;j++) if(i!=j)
        for(int k=j+1;k<11;k++) if(i!=k && !possible(p[i],p[j],p[k])) return false;
    return true;
}
bool survives(Placement p) {
    ++visited;
    if(visited>limit)return true; // bounded work, retain every unresolved case
    int widest=1, axis=-1;
    for(int j=0;j<22;j++){
        int i=j/2;
        auto &b=p[i];
        int &lo=j%2?b.yl:b.xl, &hi=j%2?b.yh:b.xh;
        int l=lo,h=hi,mid=(l+h)/2;
        if(h-l<=1)continue;
        if(h-l>widest){widest=h-l;axis=j;}
        hi=mid;
        if(!viable(p,i)){hi=h;lo=mid;return viable(p,i)&&survives(p);}
        hi=h;lo=mid;
        if(!viable(p,i)){lo=l;hi=mid;return survives(p);}
        lo=l;
    }
    if(axis<0)return true; // unresolved, never silently prune
    auto &b=p[axis/2];
    int &lo=axis%2?b.yl:b.xl, &hi=axis%2?b.yh:b.xh;
    int h=hi,mid=(lo+hi)/2;
    hi=mid;
    if(survives(p))return true;
    hi=h;lo=mid;
    return survives(p);
}
// These two entire leaves are handled by unit_square_exclusion (WIDE)
// or unit_square_rigidity (default), after
// relabelling and (for the second copy) reflecting vertically.
int incumbent(){
    const int px[]={2,4,0,6,2,4,0,6,3,1,5};
    const int py[]={0,0,2,2,4,4,6,6,7,9,9};
    for(int flip:{0,1}){
        array<int,11> key;
        for(int j=0;j<11;j++)
            key[j]=scale*(px[j]+(W+1)*(flip?9-py[j]:py[j]));
        sort(key.begin(),key.end());
        if(key==selected)return 1<<flip;
    }
    return 0;
}
unsigned seen=0;
void grow(int d, Mask c) {
    ++nodes[d];
    int size=0;
    for(auto m:c.bits) size+=__builtin_popcountll(m);
    for(int a=0;a<words;a++)while(c.bits[a]){
        if(d+size<11)return;
        int i=a*64+__builtin_ctzll(c.bits[a]);
        --size; c.bits[a]&=c.bits[a]-1;
        selected[d]=i;
        if(d==10){
            ++hits;
            Placement p;
            for(int j=0;j<11;j++)p[j]=box[selected[j]];
            int which=incumbent();
            seen|=which;
            if((which || survives(p)) && ++kept <= 10){for(int j:selected)printf("(%d,%d) ",j%(W+1),j/(W+1));puts("");}
            continue;
        }
        Mask sub=c;
        for(int j=0;j<d;j++){
            auto &v=allowed[selected[j]][i];
            for(int k=0;k<words;k++)sub.bits[k]&=v.bits[k];
        }
        grow(d+1,sub);
    }
}
int main(){
    Mask c={};
    for(int i=0;i<N;i++){
#ifdef WIDE
        // Retain seven columns and either ten or nineteen rows.
        if (i%(W+1)%scale) continue;
#endif
        int x=unit*(i%(W+1)),y=unit*(i/(W+1));
        box[i]={max(0,x-rx),min(W*unit,x+rx),max(0,y-ry),min(H*unit,y+ry)};
        c.bits[i/64]|=1ULL<<(i%64);
    }
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)
        if(possible(box[i],box[j],box[k]))
            allowed[i][j].bits[k/64]|=1ULL<<(k%64);
    grow(0,c);
    for(auto p:nodes)printf("%llu ",(unsigned long long)p);
    printf("coarse=%llu\n",(unsigned long long)hits);
    printf("refinement nodes=%llu survivors=%llu\n",(unsigned long long)visited,(unsigned long long)kept);
    return kept==2 && seen==3 ? 0 : 1;
}
