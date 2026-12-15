// Exact bounded replacement search about the documented 31-word code.
// No claim concerning codes outside this neighborhood.
#include <bits/stdc++.h>
using namespace std;
constexpr int N=10, M=59049; constexpr uint32_t MASK=0x55555;
uint32_t code[M];
int init[]={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111};
inline uint32_t eq(uint32_t a,uint32_t b){uint32_t x=a^b;return ~(x|(x>>1))&MASK;}
inline bool bad(uint32_t a,uint32_t b,uint32_t c){return (eq(a,b)|eq(a,c)|eq(b,c))==MASK;}
vector<int> C(begin(init),end(init));
struct Can{int x;vector<uint32_t> covers;int bads;};
void cover(const vector<uint32_t>& edges,uint32_t d,int k,vector<uint32_t>& ans){
 uint32_t e=0;
 for(uint32_t x:edges)if(!(x&d)){e=x;break;}
 if(!e){ans.push_back(d);return;}
 if(k==0)return;
 uint32_t b=e&-e;
 cover(edges,d|b,k-1,ans);
 cover(edges,d|(e^b),k-1,ans);
}
int main(int argc,char**argv){
 for(int i=0;i<M;i++){int j=i;for(int k=0;k<N;k++){code[i]|=(j%3)<<(2*k);j/=3;}}
 int K=argc>1?atoi(argv[1]):3;
 if(K<0||K>7)return 2;
 for(int i=0;i<31;i++)for(int j=i+1;j<31;j++)for(int k=j+1;k<31;k++)
   if(bad(code[C[i]],code[C[j]],code[C[k]]))return 3;
 vector<Can> cand; int hist[32]={};
 for(int x=0;x<M;x++){
  if(find(C.begin(),C.end(),x)!=C.end())continue;
  vector<uint32_t> edges;
  for(int i=0;i<31;i++)for(int j=i+1;j<31;j++)
    if(bad(code[x],code[C[i]],code[C[j]]))edges.push_back((1u<<i)|(1u<<j));
  vector<uint32_t> a;
  cover(edges,0,K,a);sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
  if(!a.empty()){
   int d=31;for(auto z:a)d=min(d,__builtin_popcount(z));
   hist[d]++;cand.push_back({x,a,(int)edges.size()});
  }
 }
 cerr<<"candidates "<<cand.size()<<" min-cover histogram ";
 for(int i=0;i<=K;i++)cerr<<i<<":"<<hist[i]<<" ";cerr<<endl;
 unordered_map<uint32_t,vector<int>> pools;
 function<void(uint32_t,int,int,int)> expand=[&](uint32_t d,int n,int j,int x){
   if(!n){pools[d].push_back(x);return;}
   for(int i=j;i<31;i++)if(!(d>>i&1))expand(d|(1u<<i),n-1,i+1,x);
 };
 for(auto &c:cand)for(auto d:c.covers)expand(d,K-__builtin_popcount(d),0,c.x);
 int maxp=0,tried=0,best=0;vector<pair<int,uint32_t>> order;
 for(auto& [d,p]:pools){
   sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
   maxp=max(maxp,(int)p.size());
   if((int)p.size()>=K+1)order.push_back({p.size(),d});
 }
 sort(order.rbegin(),order.rend());
 cerr<<"pools "<<pools.size()<<" eligible "<<order.size()<<" max "<<maxp<<endl;
 for(auto [sz,d]:order){
   auto &p=pools[d]; vector<int> keep;
   for(int i=0;i<31;i++)if(!(d>>i&1))keep.push_back(C[i]);
   vector<int> a;
   function<bool(int)> dfs=[&](int pos){
     if((int)a.size()==K+1)return true;
     for(int j=pos;j+(K+1-(int)a.size())<=(int)p.size();j++){
       int x=p[j];bool ok=1;
       for(int y:a){
         for(int z:keep)if(bad(code[x],code[y],code[z])){ok=0;break;}
         if(!ok)break;
       }
       if(!ok)continue;
       for(int u=0;u<(int)a.size();u++)for(int v=u+1;v<(int)a.size();v++)
         if(bad(code[x],code[a[u]],code[a[v]]))ok=0;
       if(!ok)continue;
       a.push_back(x);best=max(best,(int)a.size());
       if(dfs(j+1))return true;a.pop_back();
     }
     return false;
   };
   tried++;
   if(dfs(0)){
     cout<<"FOUND ";for(int z:keep)cout<<z<<",";for(int z:a)cout<<z<<",";cout<<endl;return 1;
   }
 }
 cerr<<"No improvement. tried "<<tried<<" deepest attempted prefix "<<best<<endl;
}
