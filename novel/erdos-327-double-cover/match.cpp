// Generate a stream of augmenting paths in the bipartite double cover.
// Usage: ./match largestPrime multiplier cutoff > paths
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv) {
  if(argc!=4)return 1;
  int p=atoi(argv[1]),k=atoi(argv[2]),X=atoi(argv[3]);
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
  vector<vector<int>> g(n);
  // Reduced ratio u:v. A forbidden pair is (ut,vt) with (u+v)|kt.
  for(int v:s){
    if(1LL*v*v>1LL*k*X)break;
    for(int u:s){
      if(u>=v)break;
      if(gcd(u,v)!=1)continue;
      int d=(u+v)/gcd(u+v,k);
      if(d>X/v||id[d]<0)continue;
      for(int m:s){
        if(m>X/(v*d))break;
        g[id[v*d*m]].push_back(id[u*d*m]);
      }
    }
  }
  vector<int> l(n,-1),r(l),seen(l),parent(l),q;
  int stamp=0;
  double sum=0;
  for(int b=0;b<n;b++){
    for(int a:g[b])g[a].push_back(b);
    for(int side=0;side<2;side++){
      ++stamp;
      if(l[b]<0){
        seen[b]=stamp;q.clear();q.push_back(b);
        bool done=false;
        for(int j=0;j<(int)q.size()&&j<350&&!done;j++){
          int x=q[j];
          for(int y:g[x]){
            int z=r[y];
            if(z<0){
              cout<<s[b]<<' '<<side;
              while(true){
                cout<<' '<<s[x]<<' '<<s[y];
                int old=l[x];l[x]=y;r[y]=x;
                if(x==b)break;
                y=old;x=parent[x];
              }
              cout<<'\n';sum+=1./s[b];done=true;break;
            }
            if(seen[z]!=stamp){seen[z]=stamp;parent[z]=x;q.push_back(z);}
          }
        }
      }
      swap(l,r);
    }
  }
  cerr<<p<<" "<<k<<" "<<n<<" "<<1-D*sum/2<<endl;
}
