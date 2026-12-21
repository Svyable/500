// Untrusted search for clique packings on smooth prefixes. Each output line
// gives a threshold, then zero-delimited replacement groups (id, vertices).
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
  if(p!=89||k<1||k>499||X!=12000||cap!=32)return 1;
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
      if(1LL*v*v>1LL*X)break;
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
    // For prime k and v^2 > X, only u+v = k*d can contribute.
    for(int d:s){
      if(1LL*k*d*d>2LL*X)break;
      for(int i=upper_bound(s.begin(),s.end(),k*d/2)-s.begin();i<n;i++){
        int v=s[i],u=k*d-v;
        if(u<=0||v>X/d)break;
        if(v*v<=X||id[u]<0||gcd(u,v)!=1)continue;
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
  vector<vector<int>> groups;
  vector<int> g(n,-1),seen(n,-1),parent(n),q;
  double sum=0;
  vector<int> changed;
  auto emit=[&](int b){
    sort(changed.begin(),changed.end());
    changed.erase(unique(changed.begin(),changed.end()),changed.end());
    cout<<s[b];
    for(int i:changed){
      cout<<" 0 "<<i;
      for(int a:groups[i])cout<<" "<<s[a];
    }
    cout<<"\n";
    changed.clear();
  };
  for(int b=0;b<n;b++){
    for(int i=0;i<len[b];i++){
      int a=adj[start[b]+i]; adj[start[a]+len[a]++]=b;
    }
    // Follow replacements until the displaced vertex can join a whole group.
    // A path may visit each group at most once.
    q.clear();q.push_back(b);seen[b]=b;
    bool ok=false;
    for(int j=0;j<(int)q.size()&&!ok;j++){
      int x=q[j];
      for(int i=0;i<len[x];i++){
        int h=g[adj[start[x]+i]];
        if(h<0)continue;
        bool used=false;
        for(int a=x;a!=b;a=parent[a])if(g[a]==h)used=true;
        if(used)continue;
        int z=-1;
        for(int y:groups[h])if(x==y||1LL*k*s[x]*s[y]%(s[x]+s[y])){
          if(z!=-1){z=-2;break;}
          z=y;
        }
        if(z==-1){
          groups[h].push_back(x);
          while(true){
            changed.push_back(h);int old=g[x];g[x]=h;
            if(x==b)break;
            int a=parent[x];for(int& y:groups[old])if(y==x)y=a;
            h=old;x=a;
          }
          sum+=1./s[b];emit(b);ok=true;break;
        }
        if(z>=0&&seen[z]!=b&&q.size()<(size_t)cap){seen[z]=b;parent[z]=x;q.push_back(z);}
      }
    }
    if(!ok){g[b]=groups.size();groups.push_back({b});}
  }
  cerr<<p<<" "<<k<<" "<<n<<" "<<1-D*sum<<endl;
}

