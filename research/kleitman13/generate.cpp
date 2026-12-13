#include <bits/stdc++.h>
using namespace std;
constexpr int N=13,K=1<<N,Q=128;
#ifdef CLASSIFY
constexpr int B=256;
#else
constexpr int B=255;
#endif
using Bits=array<uint64_t,Q>;
array<vector<uint16_t>,K> gone;
vector<array<uint16_t,4>> parts;
int lg(const int s){return __builtin_ctz((unsigned)s);}
int cost0(int s){return gone[s].size();}
bool bit(const Bits&b,int s){return b[s>>6]>>(s&63)&1;}
int add(Bits&b,int s){int total=0;for(int v:gone[s])if(!bit(b,v)){b[v>>6]|=1ULL<<(v&63);++total;}return total;}
int cost(const Bits&b,int s,int max){int n=0;for(int v:gone[s])if(!bit(b,v)&&++n>max)return n;return n;}
void pre(){
 for(int s=0;s<K;s++){
  auto &g=gone[s]; g.push_back(s);
  if(s==0)continue;
  vector<bool>seen(K);seen[s]=1;
  for(size_t j=0;j<g.size()&&g.size()<=B;j++){
   int x=g[j];
   for(int l=x;l;l&=l-1){
    int i=lg(l), y=x^(1<<i);
    if(!seen[y])seen[y]=1,g.push_back(y);
    if(i+1<N && !(x>>(i+1)&1)){y|=1<<(i+1);if(!seen[y])seen[y]=1,g.push_back(y);}
   }
  }
 }
}
void enum_parts(int rest,int m,array<uint16_t,4>&a){
 if(m==3){if(rest){a[m]=rest;parts.push_back(a);}return;}
 int low=1<<lg(rest);
 for (int s=rest;s; s=(s-1)&rest)
  if((s&low)&&__builtin_popcount((unsigned)(rest^s))>=3-m){a[m]=s;enum_parts(rest^s,m+1,a);}
}
struct KeyHash {size_t operator()(const Bits&b)const{uint64_t h=0;for(int i=0;i<Q;i++)if(b[i]){h=(h<<5)|(h>>59);h^=(b[i]*11400714819323198549ULL + i);}return h;}};
unordered_set<Bits,KeyHash> memo;
uint64_t nodes=0;
bool dfs(Bits& b,int rem,vector<unsigned>& pids){
 ++nodes;
 if(nodes%1000==0)cerr<<nodes<<" nstates "<<memo.size()<<" rest "<<rem<<" parts "<<pids.size()<<"\n";



#ifdef CLASSIFY
 if(rem==0){
  bool isTarget=true;
  for(int t=0;t<K;t++)
    if(bit(b,t)!=(__builtin_popcount((unsigned)t)+__builtin_popcount((unsigned)(t&3))<4)){isTarget=false;break;}
  if(isTarget){cout<<"W\n";return false;}
 }
#endif

 vector<unsigned> next;next.reserve(pids.size());
 int best=-100000;array<int,4> moves{},mc{};
 for(unsigned p:pids){
  auto A=parts[p];
  if(bit(b,A[0])||bit(b,A[1])||bit(b,A[2])||bit(b,A[3]))continue;
  next.push_back(p);
  if(next.size()>300 && best>-100000) continue;
  array<int,4> c{};
  int ok=0,mn=999,sum=0;
  for(int i=0;i<4;i++){c[i]=cost(b,A[i],rem);if(c[i]<=rem){ok++;mn=min(mn,c[i]);sum+=c[i];}}
  if(ok==0){for(int i:A)cout<<i<<" ";cout<<"\n";return false;}
  int sc= 1000*(4-ok)+mn*5+sum;
  if(sc>best){best=sc;for(int i=0;i<4;i++)moves[i]=A[i];mc=c;}
 }
 if(next.empty()){cout<<"SAT missing "<<B-rem<<": ";for(int i=0;i<K;i++)if(bit(b,i))cout<<i<<" ";cout<<"\n";return true;}
 for(int i:moves)cout<<i<<" ";cout<<"\n";
 array<int,4> idx{0,1,2,3};
 for(int i:idx){if(mc[i]>rem)continue;Bits c=b;auto n=add(c,moves[i]);if(dfs(c,rem-n,next))return true;}
 return false;
}
int main(int argc,char**argv){
 pre();array<uint16_t,4>a;enum_parts(K-1,0,a);
 sort(parts.begin(),parts.end(),[](auto a,auto b){auto f=[](auto v){array<int,4>c;for(int i=0;i<4;i++)c[i]=cost0(v[i]);sort(c.begin(),c.end());return c;};return f(a)>f(b);});
 cerr<<"partitions "<<parts.size()<<"\n";
 Bits b{};int rem=B-add(b,0);
 for(int i=1;i<argc;i++){int s=atoi(argv[i]);if(cost0(s)>B)return 1;rem-=add(b,s);}
 vector<unsigned> idx(parts.size());iota(idx.begin(),idx.end(),0);
 bool ok=dfs(b,rem,idx);cerr<<ok<<" nodes "<<nodes<<"\n";return ok;
}
