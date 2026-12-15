// Five occupied parallel planes in length eleven.
#include <algorithm>
#include <array>
#include <cstdio>
#include <stdexcept>
#include <vector>
using namespace std;
using Word = array<int,11>;
struct Signs {
  int one=0, two=0;
  Signs(const Word &v) {
    for(int j=0;j<11;++j) {
      if(v[j]==1) one|=1<<j;
      if(v[j]==2) two|=1<<j;
    }
  }
};
using Plane = vector<Signs>;
bool cross(const Signs &a,const Signs &b) {
  return (a.one & b.two) || (a.two & b.one);
}
bool triple(const Plane &v,const Plane &w) {
  // First point is fixed at zero. All remaining choices are independent.
  for(const auto &a:v) for(const auto &b:w)
    if(!cross(a,b)) return false;
  return true;
}
bool pair_test(const Plane &base,const Plane &v) {
  // First point is zero, second point is in the same plane.
  for(int i=1;i<9;++i) for(const auto &b:v)
    if(!cross(base[i],b)) return false;
  return true;
}
void need(bool ok) {
  if(!ok) throw runtime_error("census failed");
}
long long patterns=0,anchors=0,vertices=0,edges=0,triangles=0;
vector<int> selections;

int delta(int u,int v) {
  return ((u/3+3-v/3)%3)*3 + (u%3+3-v%3)%3;
}

// A mask of five words in each of two cosets, offset by the plane w.
// Test all mixed triples using two members of the first selection, then
// all mixed triples using two members of the second selection.
bool five_test(const Plane &base,const Plane &w,const Plane &negative) {
  int ban[512]={}, reverse_ban[512]={};
  for(int m:selections)
    for(int i=0;i<9;++i) if(m>>i&1) for(int j=0;j<i;++j) if(m>>j&1)
      for(int h=0;h<9;++h){
        const auto &a=base[delta(i,j)];
        int r=delta(h,j);
        if(!cross(a,w[r]))ban[m]|=1<<h;
        if(!cross(a,negative[r]))reverse_ban[m]|=1<<h;
      }
  for(int m:selections)for(int n:selections)
    if(!(ban[m]&n) && !(reverse_ban[n]&m))return true;
  return false;
}

void run(int a,int b,int c,int d){
  ++patterns;
  int k=11-a-b-c-d;
  Word power{};
  int count=1;
  for(int j=0;j<11;++j) if(j!=0 && j!=a) {
    power[j]=count;
    count*=3;
  }
  need(count==19683);
  vector<Plane> codes(count);
  int val[2048]={};
  for(int mask=0;mask<2048;++mask)
    for(int j=0;j<11;++j) if(mask>>j&1)val[mask]+=power[j];
  for(int i=0;i<count;++i){
    for(int x=0;x<3;++x) for(int y=0;y<3;++y) {
      Word row{};
      for(int j=0;j<11;++j){
        int z=j<a? x : j<a+b? y : j<a+b+c? x+y : j<a+b+c+d? x+3-y : 0;
        row[j]=(z+(power[j]?i/power[j]:0))%3;
      }
      codes[i].emplace_back(row);
    }
  }
  auto minus=[&val,&codes](int i,int j){
    // Write u-v by the ternary digit pairs giving one and two.
    const auto &u=codes[i][0],&v=codes[j][0];
    int u0=2047^u.one^u.two, v0=2047^v.one^v.two;
    int first=(u.one&v0)|(u.two&v.one)|(u0&v.two);
    int second=(v.one&u0)|(v.two&u.one)|(v0&u.two);
    return val[first]+2*val[second];
  };
  // The first nine words form the zero coset. We test a mixed triple
  // of type (0,0,x) with its first member fixed to the zero word.
  // The opposite type follows by reflection through the sum of offsets.
  vector<bool> valid(count);
  vector<int> ids;
  for(int i=1;i<count;++i)if(pair_test(codes[0],codes[i])) {
    valid[i]=true;
    ids.push_back(i);
  }
  // It suffices to sort the anchor digits within each of the four
  // nonconstant blocks. The two fixed zero digits remain zero.
  auto sorted_anchor=[&](int i){
    auto digit=[&](int j){return power[j] ? i/power[j]%3 : 0;};
    for(int j=1;j<11;++j){
      if(j==a || j==a+b || j==a+b+c || j==a+b+c+d) continue;
      if(digit(j-1)>digit(j))return false;
    }
    // On constant coordinates, scale every nonzero digit to 1.
    for(int j=11-k;j<11;++j) if(digit(j)==2)return false;
    return true;
  };
  vector<int> cache(count,-1);
  auto compatible=[&](int i,int j){
    int t=minus(i,j);
    if(cache[t]<0) cache[t]=five_test(codes[0],codes[t],codes[minus(j,i)]);
    return cache[t]!=0;
  };
  long long na=0,nv=0,ne=0,nt=0;
  for(int x:ids)if(sorted_anchor(x)){
    ++na;
    // A vertex y means V, X, Y is a full trifferent union.
    vector<int> vs;
    for(int y:ids)
      if(valid[minus(y,x)] && triple(codes[x],codes[y]))vs.push_back(y);
    nv+=vs.size();
    // Only the mixed triples V,Y,Z and X,Y,Z matter for adjacency.
    auto adjacent=[&](int y,int z){
      return triple(codes[y],codes[z]) && triple(codes[minus(y,x)],codes[minus(z,x)]);
    };
    for(size_t i=0;i<vs.size();++i){
      int y=vs[i];
      vector<int> out;
      for(size_t j=i+1;j<vs.size();++j){
        int z=vs[j];
        if(!adjacent(y,z))continue;
        ++ne;
        for(int w:out)if(adjacent(w,z)){
          ++nt;
          need(!compatible(y,w) && !compatible(y,z) && !compatible(w,z));
        }
        out.push_back(z);
      }
    }
  }
  anchors+=na;vertices+=nv;edges+=ne;triangles+=nt;
  printf("%d%d%d%d+%d %lld %lld %lld %lld\n",a,b,c,d,k,na,nv,ne,nt);
}
int main(){
  for(int i=0;i<512;++i) if(__builtin_popcount(i)==5)selections.push_back(i);
  need(selections.size()==126);
  for(int a=1;a<=8;++a) for(int b=1;b<=a;++b)
    for(int c=1;c<=b;++c)for(int d=1;d<=c;++d)
      if(a+b+c+d<=11)run(a,b,c,d);
  printf("patterns %lld, anchors %lld, vertices %lld, edges %lld, triangles %lld\n",
         patterns,anchors,vertices,edges,triangles);
  need(patterns==38 && anchors==3574 && vertices==217460 && edges==490992 && triangles==310269);
}
