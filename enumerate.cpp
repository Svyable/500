// Independent tree enumeration for the two finite orders.
// Each bit mask is an actual clause. Leaf mass is in units of 2^(-n).
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using U = std::uint64_t;
struct Clause { U pos=0, neg=0; };
constexpr U bit(int i) { return U(1)<<i; }
inline void require(bool x){ if(!x) throw std::runtime_error("control failed"); }
struct Tree {
  int m, k, n;
  std::array<Clause,64> F{};
  std::array<U,64> mass{};
  std::array<int,64> chosen{};
  U leaves=0, steps=0;
  int lastDepth=0;
  bool early;
  int x(int i,int j) const {return m+k*i+j;}
  Tree(int rows,int cols,bool first):m(rows),k(cols),n(m*(k+1)),early(first){
    require(n<63 && k>0 && m>0);
    F[0].pos=bit(m)-1;
    for(int i=0;i<m;i++) for(int j=0;j<k;j++){
      F[1+i].pos |= bit(x(i,j));
      F[1+x(i,j)].neg = bit(i)|bit(x(i,j));
    }
    for(int c=0;c<=n;c++) {
      U assignment=0;
      int group=(c==0 ? -1 : (c<=m? c-1 : (c-1-m)/k));
      if(group>=0) assignment|=bit(group);
      for(int i=0;i<m;i++) if(i!=group) assignment|=bit(x(i,0));
      if(c>m) assignment|=bit(c-1);
      for(int d=0;d<=n;d++){
        bool satisfied=(F[d].pos&assignment)||(F[d].neg&~assignment);
        require(satisfied==(c!=d));
      }
    }
  }
  Clause leaf(int id,U used,int d){
    require(((F[id].pos|F[id].neg)&~used)==0);
    ++leaves;
    if(lastDepth<d)lastDepth=d;
    mass[id]+=bit(n-d);
    return F[id];
  }
  Clause join(int v,U used,Clause L,Clause R){
    auto b=bit(v);
    require(!(used&b) && (L.pos&b) && (R.neg&b) && !(L.neg&b) && !(R.pos&b));
    Clause out{(L.pos|R.pos)&~b,(L.neg|R.neg)&~b};
    require(!(out.pos&out.neg) && !((out.pos|out.neg)&~used));
    ++steps;
    return out;
  }
  Clause selectors(int i,U used,int d){
    if(i==m)return leaf(0,used,d);
    auto next=used|bit(i);
    Clause L=selectors(i+1,next,d+1);
    Clause R=early ? leaf(1+x(i,chosen[i]),next,d+1) : block(i,0,next,d+1);
    return join(i,used,L,R);
  }
  Clause block(int i,int j,U used,int d){
    if(i==m)return selectors(0,used,d);
    if(j==k)return leaf(1+i,used,d);
    int v=x(i,j);
    auto next=used|bit(v);
    Clause L=block(i,j+1,next,d+1);
    chosen[i]=j;
    Clause R=early ? block(i+1,0,next,d+1) : leaf(1+v,next,d+1);
    return join(v,used,L,R);
  }
  void check(){
    Clause r=early ? block(0,0,0,0) : selectors(0,0,0);
    require(!(r.pos|r.neg) && steps+1==leaves);
    U sum=0;
    for(int i=0;i<=n;i++){require(mass[i]>0);sum+=mass[i];}
    require(sum==bit(n));
    std::cout<<m<<" "<<k<<" "<<early<<" "<<steps<<" "<<leaves<<" "<<lastDepth;
    for(int i=0;i<=n;i++) std::cout<<" "<<mass[i];
    std::cout<<"\n";
  }
};
int main(){for(int m:{12,13}) for(bool early:{true,false}) Tree(m,3,early).check();}
