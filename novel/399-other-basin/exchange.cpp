// Exact bounded-exchange exclusion around a 32-set with B>0 bad triples.
// Target: a 32-word trifferent code intersecting the given set in >= 32-D
// words. Delete d (3<=d<=D) words hitting every bad triple, add d external
// words. External word x can be added only if deletion set D covers every
// conflict edge {i,j} with (x,code_i,code_j) bad. Enumerate minimal covers
// per candidate, expand to exact-size deletion sets hitting bad triples,
// pool candidates by D, DFS for d mutually compatible additions.
#include <bits/stdc++.h>
using namespace std;
const int N=10,W=59049;
int dig_[W][N]; int mask_[W][3];
inline bool rain(int a,int b,int c){
  return ((mask_[a][0]&mask_[b][1]&mask_[c][2])|(mask_[a][0]&mask_[b][2]&mask_[c][1])
        | (mask_[a][1]&mask_[b][0]&mask_[c][2])|(mask_[a][1]&mask_[b][2]&mask_[c][0])
        | (mask_[a][2]&mask_[b][0]&mask_[c][1])|(mask_[a][2]&mask_[b][1]&mask_[c][0]))!=0;
}
int main(int argc,char**argv){
  for(int w=0;w<W;w++){int x=w;for(int i=0;i<N;i++){dig_[w][i]=x%3;x/=3;mask_[w][dig_[w][i]]|=1<<i;}}
  vector<int> code={243,4237,4424,5522,6795,9061,10385,13725,17206,18328,21770,21990,25561,27044,27654,28920,32490,33639,34559,35472,38458,40405,41690,42472,44466,47920,49186,50667,54085,54120,56063,56868};
  int Dmax=argc>1?atoi(argv[1]):7;
  if(argc>2){code.clear();for(int i=2;i<argc;i++)code.push_back(atoi(argv[i]));}
  int M=code.size();
  vector<char> inCode(W,0); for(int w:code)inCode[w]=1;
  vector<array<int,3>> bad;
  for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)for(int k=j+1;k<M;k++)
    if(!rain(code[i],code[j],code[k]))bad.push_back({i,j,k});
  cerr<<"M="<<M<<" B="<<bad.size()<<" Dmax="<<Dmax<<"\n";
  auto hitsBad=[&](uint32_t D){
    for(auto&t:bad) if(!(D>>t[0]&1)&&!(D>>t[1]&1)&&!(D>>t[2]&1))return false;
    return true;
  };
  struct Cand{int x; vector<uint32_t> covers; int edges;};
  vector<Cand> cand; int hist[40]={};
  function<void(const vector<uint32_t>&,uint32_t,int,vector<uint32_t>&)> coverGen=
    [&](const vector<uint32_t>& edges,uint32_t D,int budget,vector<uint32_t>& ans){
      uint32_t e=0; for(uint32_t ed:edges) if(!(ed&D)){e=ed;break;}
      if(!e){ans.push_back(D);return;}
      if(budget==0)return;
      uint32_t b=e&-e;
      coverGen(edges,D|b,budget-1,ans);
      coverGen(edges,D|(e^b),budget-1,ans);
    };
  for(int x=0;x<W;x++){
    if(inCode[x])continue;
    vector<uint32_t> edges;
    for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)
      if(!rain(x,code[i],code[j]))edges.push_back((1u<<i)|(1u<<j));
    vector<uint32_t> covers;
    coverGen(edges,0,Dmax,covers);
    sort(covers.begin(),covers.end());
    covers.erase(unique(covers.begin(),covers.end()),covers.end());
    // keep only covers that can be extended to a bad-hitting set within Dmax:
    // always possible by adding vertices if size<Dmax or already hits
    vector<uint32_t> keep;
    for(uint32_t c:covers) if((int)__builtin_popcount(c)<Dmax || hitsBad(c)) keep.push_back(c);
    if(!keep.empty()){
      int dmin=99; for(auto c:keep)dmin=min(dmin,(int)__builtin_popcount(c));
      hist[dmin]++; cand.push_back({x,keep,(int)edges.size()});
    }
  }
  cerr<<"candidates with cover<="<<Dmax<<": "<<cand.size()<<" min-cover hist:";
  for(int i=0;i<=Dmax;i++)cerr<<" "<<i<<":"<<hist[i];
  cerr<<"\n";
  for(int d=0;d<=Dmax;d++){
    unordered_map<uint32_t,vector<int>> pools;
    function<void(uint32_t,int,int,int)> expand=[&](uint32_t D,int need,int start,int x){
      if(need==0){ if(hitsBad(D)) pools[D].push_back(x); return; }
      for(int i=start;i<=M-need;i++) if(!(D>>i&1)) expand(D|(1u<<i),need-1,i+1,x);
    };
    for(auto&c:cand)for(uint32_t cov:c.covers){
      int sz=__builtin_popcount(cov);
      if(sz>d)continue;
      expand(cov,d-sz,0,c.x);
    }
    int maxp=0,eligible=0; long long nodes=0; int deepest=0;
    vector<pair<int,uint32_t>> order;
    for(auto&kv:pools){
      auto&p=kv.second; sort(p.begin(),p.end()); p.erase(unique(p.begin(),p.end()),p.end());
      maxp=max(maxp,(int)p.size());
      if((int)p.size()>=d && d>0)order.push_back({(int)p.size(),kv.first});
    }
    sort(order.rbegin(),order.rend());
    eligible=order.size();
    bool found=false; vector<int> foundCode;
    for(auto&pr:order){
      uint32_t D=pr.second; auto&p=pools[D];
      vector<int> keep; for(int i=0;i<M;i++)if(!(D>>i&1))keep.push_back(code[i]);
      vector<int> chosen;
      function<bool(int)> dfs=[&](int pos)->bool{
        nodes++;
        if((int)chosen.size()==d)return true;
        for(int j=pos;j+(d-(int)chosen.size())<=(int)p.size();j++){
          int x=p[j]; bool ok=true;
          for(int y:chosen){ for(int z:keep) if(!rain(x,y,z)){ok=false;break;} if(!ok)break; }
          if(ok) for(int a=0;a<(int)chosen.size()&&ok;a++)
            for(int b=a+1;b<(int)chosen.size();b++) if(!rain(x,chosen[a],chosen[b]))ok=false;
          if(!ok)continue;
          chosen.push_back(x); deepest=max(deepest,(int)chosen.size());
          if(dfs(j+1))return true;
          chosen.pop_back();
        }
        return false;
      };
      if(dfs(0)){found=true;foundCode=keep;for(int x:chosen)foundCode.push_back(x);break;}
    }
    cout<<"d="<<d<<" pools="<<pools.size()<<" eligible="<<eligible<<" maxPool="<<maxp
        <<" dfsNodes="<<nodes<<" deepest="<<deepest<<" found="<<(found?1:0)<<"\n";
    if(found){
      sort(foundCode.begin(),foundCode.end());
      int B=0;for(int i=0;i<(int)foundCode.size();i++)for(int j=i+1;j<(int)foundCode.size();j++)
        for(int k=j+1;k<(int)foundCode.size();k++)if(!rain(foundCode[i],foundCode[j],foundCode[k]))B++;
      cout<<"FOUND size="<<foundCode.size()<<" B="<<B<<" code:";
      for(int w:foundCode)cout<<" "<<w;
      cout<<"\n";
      return 0;
    }
  }
  cout<<"NO 32-code within deletion radius "<<Dmax<<" of the given 32-set\n";
  return 0;
}
