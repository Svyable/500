// Length-eleven census by direct symbol comparisons.
// No canonicalization of the first nonzero coset, and no sum test for a triple.
#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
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
long long all_triples=0,all_four=0,patterns=0;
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
  const int n=ids.size();
  // An edge completes its two endpoints and the zero coset to a
  // trifferent union of three planes. Store only forward edges.
  vector<vector<int>> links(n);
  vector<vector<bool>> adjacent(n,vector<bool>(n));
  long long triples=0,four=0;
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
    if(!valid[minus(ids[j],ids[i])] || !triple(codes[ids[i]],codes[ids[j]]))continue;
    ++triples;
    links[i].push_back(j); adjacent[i][j]=true;
  }
  // Triangles already check all pairs and all triples using the zero
  // coset. It remains to test one word in each nonzero coset.
  set<pair<int,int>> used;
  for(int i=0;i<n;++i) for(int j:links[i]) for(int h:links[j]){
    if(!adjacent[i][h]) continue;
    if(!triple(codes[minus(ids[j],ids[i])],codes[minus(ids[h],ids[i])]))continue;
    // This is one four-plane completion. No pair of nonzero offsets
    // may occur twice, since the zero coset is the third fixed member.
    need(used.emplace(i,j).second);
    need(used.emplace(i,h).second);
    need(used.emplace(j,h).second);
    printf("four %d %d %d\n",ids[i],ids[j],ids[h]);
    ++four;
  }
  if(four)need(a==4&&b==3&&c==2&&d==2);
  all_triples+=triples;
  all_four+=four;
  printf("%d%d%d%d+%d %d %lld %lld\n",a,b,c,d,k,n,triples,four);fflush(stdout);
}
int main(){
  for(int a=1;a<=8;++a) for(int b=1;b<=a;++b)
    for(int c=1;c<=b;++c)for(int d=1;d<=c;++d)
      if(a+b+c+d<=11)run(a,b,c,d);
  need(patterns==38 && all_triples==2736360 && all_four==576);
  printf("patterns %lld, triples %lld, four-plane sets %lld\n",patterns,all_triples,all_four);
}
