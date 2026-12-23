// Untrusted generator for the P-smooth prefixes. Emits the same path format as match.cpp.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv) {
  if(argc!=5)return 1;
  ios::sync_with_stdio(false);
  int p=atoi(argv[1]),k=atoi(argv[2]),X=atoi(argv[3]),cap=atoi(argv[4]);
  if(p<5||p>5000||k<1||k>2||X<10||X>600000000||cap<1)return 1;
  vector<int> s{1};
  double D=1;
  for(int i=2;i<=p;i++){
    bool prime=true;
    for(int j=2;j*j<=i;j++)if(i%j==0)prime=false;
    if(!prime)continue;
    D*=1-1./i;
    for(size_t j=0;j<s.size();j++)if(s[j]<=X/i)s.push_back(i*s[j]);
  }
  sort(s.begin(),s.end());
  int n=s.size();
  vector<int> id(X+1,-1);
  for(int i=0;i<n;i++)id[s[i]]=i;
  auto edges=[&](auto emit){
    for(int v:s){
      if(1LL*v*v>1LL*k*X)break;
      for(int u:s){
        if(u>=v)break;
        if(gcd(u,v)!=1)continue;
        int d=(u+v)/gcd(u+v,k);
        if(d>X/v||id[d]<0)continue;
        for(int m:s){
          if(m>X/(v*d))break;
          emit(id[u*d*m],id[v*d*m]);
        }
      }
    }
  };
  vector<size_t> start(n+1);
  edges([&](int a,int b){++start[a+1];++start[b+1];});
  partial_sum(start.begin(),start.end(),start.begin());
  cerr<<"vertices "<<n<<" arcs "<<start.back()<<endl;
  vector<int> adj(start.back()),len(n);
  edges([&](int a,int b){adj[start[b]+len[b]++]=a;});
  vector<int>().swap(id);
  vector<int> l(n,-1),r(l),seen(l),parent(l),q,first(n),other(n);
  int stamp=0;
  double sum=0;
  for(int b=0;b<n;b++){
    for(int i=0;i<len[b];i++){
      int a=adj[start[b]+i];
      adj[start[a]+len[a]++]=b;
    }
    for(int side=0;side<2;side++){
      ++stamp;
      if(l[b]<0){
        seen[b]=stamp;q.clear();q.push_back(b);
        for(int j=0;j<(int)q.size();j++){
          int x=q[j];
          // A successful augmentation leaves every previously occupied vertex occupied.
          int& i=first[x];
          while(i<len[x] && r[adj[start[x]+i]]>=0)++i;
          if(i<len[x]){
            int y=adj[start[x]+i];
            cout<<s[b]<<' '<<side;
            while(true){
              cout<<' '<<s[x]<<' '<<s[y];
              int old=l[x];l[x]=y;r[y]=x;
              if(x==b)break;
              y=old;x=parent[x];
            }
            cout<<'\n';sum+=1./s[b];break;
          }
          for(int h=0;h<len[x] && (int)q.size()<cap;h++){
            int z=r[adj[start[x]+h]];
            if(seen[z]!=stamp){seen[z]=stamp;parent[z]=x;q.push_back(z);}
          }
        }
      }
      swap(l,r);swap(first,other);
    }
  }
  cerr<<p<<" "<<k<<" "<<n<<" "<<1-D*sum/2<<endl;
}
