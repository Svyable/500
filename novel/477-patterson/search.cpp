// Bounded witness search only. An exhausted budget is not a refutation.
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <random>
#include <numeric>
using namespace std;
int n, p[40], v[40], loc[40], countCases, missed;
long long fuel;
bool emitWitnesses;
int startAt[40],lengthOf[40];
bool dfs(int d) {
  if (--fuel<0) return false;
  if (!d) return true;
  unsigned taken=0;
  bool skip[40]={};
  int lastEmpty=0;
  for(int i=1;i<=n;i++){
    if(startAt[i]==i){
      bool empty=true;
      for(int j=i;j<i+lengthOf[i];j++) if(v[j]>=0)empty=false;
      if(empty){skip[i]=(lastEmpty==lengthOf[i]);lastEmpty=lengthOf[i];}
    }
    if(v[i]>=0 && v[p[i]]>=0){
      unsigned bit=1u<<abs(v[i]-v[p[i]]);
      if(taken&bit)return false;
      taken|=bit;
    }
  }
  if(taken&(1u<<d))return dfs(d-1);
  for (int a=0;a+d<=n;++a) {
    int b=a+d;
    for(int e=1;e<=n;++e) for(int t=0;t<2;++t) {
      if(skip[startAt[e]])continue;
      int i=t?e:p[e], j=t?p[e]:e;
      if ((v[i]>=0 && v[i]!=a)||(v[j]>=0 && v[j]!=b)||
          (loc[a]>=0 && loc[a]!=i)||(loc[b]>=0 && loc[b]!=j)) continue;
      int x=v[i],y=v[j];
      v[i]=a; v[j]=b; loc[a]=i; loc[b]=j;
      if(dfs(d-1))return true;
      v[i]=x; v[j]=y;
      if(x<0)loc[a]=-1;
      if(y<0)loc[b]=-1;
      if(fuel<0)return false;
    }
  }
  return false;
}
// Try permutations with a fixed zero first. Only a perfect score is
// accepted, and the same permutation checks run after either search.
bool swaps(int target) {
  mt19937 rng(477);
  auto score=[](){
    unsigned seen=0;
    for(int i=1;i<=n;++i) seen|=1u<<abs(v[i]-v[p[i]]);
    return __builtin_popcount(seen);
  };
  for(int trial=0;trial<20;++trial) {
    iota(v,v+n+1,0);
    shuffle(v+1,v+n+1,rng);
    swap(v[0],v[target]);
    int best=score();
    for(int j=0;j<10000 && best<n;++j) {
      int a=rng()%(n+1),b=rng()%(n+1);
      if(a==target||b==target||a==b)continue;
      swap(v[a],v[b]);
      int next=score();
      if(next>=best || (next==best-1 && rng()%60==0))best=next;
      else swap(v[a],v[b]);
    }
    if(best==n)return true;
  }
  return false;
}
vector<int> legs;
void parts(int r,int top) {
  if(r) {
    for(int l=min(r,top);l>0;l--) {
      legs.push_back(l); parts(r-l,l); legs.pop_back();
    }
    return;
  }
  if(legs.size()<3||(legs[0]==3&&legs[1]==1))return;
  vector<int> test{0};
  int k=0,last=0;
  for(int l:legs) {
    for(int i=1;i<=l;i++) {
      ++k; p[k]=i==1?0:k-1;
      startAt[k]=k-i+1; lengthOf[k]=l;
      if(l!=last)test.push_back(k);
    }
    last=l;
  }
  for(int d:test) {
    ++countCases;
    bool found=d==0 && swaps(d);
    if(!found) {
      fill(v,v+n+1,-1);fill(loc,loc+n+1,-1);v[d]=0;loc[0]=d;
      fuel=2000000;
      found=dfs(n);
    }
    if(!found) {
      ++missed;
      cerr<<(fuel<0?"timeout":"exhausted")<<" "<<n<<" "<<d;
      for(int l:legs)cerr<<" "<<l;
      cerr<<endl;
    } else {
      unsigned mask=0,ws=0;
      for(int i=0;i<=n;i++){
        if(v[i]<0||v[i]>n)abort();
        mask|=1u<<v[i];
        if(i)ws|=1u<<abs(v[i]-v[p[i]]);
      }
      if(v[d]!=0||mask!=(2u<<n)-1||ws+1!=mask)abort();
      if (emitWitnesses) {
        cout<<"W "<<legs.size();
        for(int l:legs)cout<<" "<<l;
        cout<<" "<<d;
        for(int i=0;i<=n;i++)cout<<" "<<v[i];
        cout<<"\n";
      }
    }
  }
}
int main(int argc,char**argv){
  int maxN=argc>1?atoi(argv[1]):16;
  emitWitnesses=argc>2;
  if(maxN>29||maxN<3)return 2;
  for(n=3;n<=maxN;n++){
    countCases=missed=0;parts(n,n);
    cout<<n<<" "<<countCases<<" "<<missed<<endl;
  }
}
