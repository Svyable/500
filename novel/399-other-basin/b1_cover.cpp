// Independent cover-based B<=Bmax neighbourhood exclusion around code32
// (Atlas #399).  Computational label, not kernel-checked.
// Pool word w for deletion set D iff badR(D)<=Bmax and uncovered blocking
// edges of w <= Bmax-badR(D) -- the pool necessity proved in Lean
// (OtherBasin.lean).  Enumerate near-covers per w by branching (add an
// endpoint / allow an uncovered edge, matching lower-bound prune), keep
// minimal covers, expand to exact |D|=d, pool by D, DFS with exact
// incremental bad-triple accounting pruning above Bmax.
// Cross-checks: poolTot/dfsNodes for d=1..6 agree exactly with the
// independent subcube enumeration in b1_neighborhood.cpp; positive
// control Bmax=2, d=1 finds the 9061->2257 neighbour with B=2.
// Usage: b1_cover [dmin] [dmax] [Bmax] [shard] [shards]  (OpenMP if compiled in)
// Sharding (Golomb spine clone): pool for deletion mask D belongs to shard
// splitmix32(D) % shards (raw D%shards is 83% imbalanced at d=6: low mask
// bits correlate with the bad triples); shards partition pools exactly, so
// dfsNodes sum to the unsharded totals (checked in check.sh at d=6,7).
// Radius nine is sized in RADIUS9-SIZING.md; run it as parallel leaves.
#include <bits/stdc++.h>
using namespace std;
const int N=10,W=59049;
int dig_[W][N]; int mask_[W][3];
inline bool rain(int a,int b,int c){
  return ((mask_[a][0]&mask_[b][1]&mask_[c][2])|(mask_[a][0]&mask_[b][2]&mask_[c][1])
        | (mask_[a][1]&mask_[b][0]&mask_[c][2])|(mask_[a][1]&mask_[b][2]&mask_[c][0])
        | (mask_[a][2]&mask_[b][0]&mask_[c][1])|(mask_[a][2]&mask_[b][1]&mask_[c][0]))!=0;
}
[[noreturn]] void fail(const string&m){cerr<<"FAIL: "<<m<<"\n";exit(1);}
int main(int argc,char**argv){
  int dmin=argc>1?atoi(argv[1]):1;
  int dmax=argc>2?atoi(argv[2]):7;
  int Bmax=argc>3?atoi(argv[3]):1;
  int shard=argc>4?atoi(argv[4]):0;
  int shards=argc>5?atoi(argv[5]):1;
  if(shards<1||shard<0||shard>=shards) fail("bad shard");
  for(int w=0;w<W;w++){int x=w;for(int i=0;i<N;i++){dig_[w][i]=x%3;x/=3;mask_[w][dig_[w][i]]|=1<<i;}}
  vector<int> code={243,4237,4424,5522,6795,9061,10385,13725,17206,18328,21770,21990,25561,27044,27654,28920,32490,33639,34559,35472,38458,40405,41690,42472,44466,47920,49186,50667,54085,54120,56063,56868};
  int M=code.size();
  vector<char> inCode(W,0); for(int w:code)inCode[w]=1;
  vector<array<int,3>> bad;
  for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)for(int k=j+1;k<M;k++)
    if(!rain(code[i],code[j],code[k]))bad.push_back({i,j,k});
  if(bad.size()!=2) fail("code32 B!=2");
  auto badR=[&](uint32_t D){int r=0;for(auto&t:bad)if(!(D>>t[0]&1)&&!(D>>t[1]&1)&&!(D>>t[2]&1))r++;return r;};

  // Candidate near-covers per external word, budget dmax, allowance Bmax.
  struct Cand{int x; vector<uint32_t> covers; vector<uint32_t> edges;};
  vector<Cand> cand;
  long long branchNodes=0;
  for(int x=0;x<W;x++){
    if(inCode[x])continue;
    vector<uint32_t> edges;
    for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)
      if(!rain(x,code[i],code[j]))edges.push_back((1u<<i)|(1u<<j));
    vector<uint32_t> covers;
    // state: D, allowed uncovered edge masks (up to Bmax, stored packed list)
    function<void(uint32_t,vector<uint32_t>&)> gen=[&](uint32_t D, vector<uint32_t>& allowed){
      branchNodes++;
      uint32_t e=0;
      for(uint32_t ed:edges){
        if(ed&D) continue;
        if(find(allowed.begin(),allowed.end(),ed)!=allowed.end()) continue;
        e=ed;break;
      }
      if(!e){covers.push_back(D);return;}
      if((int)__builtin_popcount(D)>=dmax){
        // can only allow remaining edges
        int rem=0; for(uint32_t ed:edges) if(!(ed&D)&&find(allowed.begin(),allowed.end(),ed)==allowed.end()) rem++;
        if(rem+(int)allowed.size()<=Bmax) covers.push_back(D);
        return;
      }
      // matching lower-bound prune: greedy matching on uncovered edges;
      // each addition covers at most... a vertex can cover several matching
      // edges? No: matching edges are disjoint, one vertex hits one edge.
      // Allowed edges can absorb Bmax-|allowed| of them.
      {
        uint32_t used=0; int matching=0;
        for(uint32_t ed:edges){
          if(ed&D) continue;
          if(find(allowed.begin(),allowed.end(),ed)!=allowed.end()) continue;
          if(ed&used) continue;
          used|=ed; matching++;
        }
        int canAllow=Bmax-(int)allowed.size();
        if((int)__builtin_popcount(D)+max(0,matching-canAllow)>dmax) return;
      }
      uint32_t b=e&-e;
      gen(D|b,allowed);
      gen(D|(e^b),allowed);
      if((int)allowed.size()<Bmax){allowed.push_back(e);gen(D,allowed);allowed.pop_back();}
    };
    vector<uint32_t> allowed;
    gen(0,allowed);
    sort(covers.begin(),covers.end());
    covers.erase(unique(covers.begin(),covers.end()),covers.end());
    // keep only minimal covers: expansions of a superset cover are
    // contained in expansions of its subset cover
    sort(covers.begin(),covers.end(),[](uint32_t a,uint32_t b){
      return __builtin_popcount(a)<__builtin_popcount(b);});
    vector<uint32_t> minimal;
    for(uint32_t c:covers){
      bool sub=false;
      for(uint32_t m:minimal) if((m&c)==m){sub=true;break;}
      if(!sub) minimal.push_back(c);
    }
    if(!minimal.empty()) cand.push_back({x,move(minimal),move(edges)});
  }
  cerr<<"candidates="<<cand.size()<<" branchNodes="<<branchNodes<<"\n";

  for(int d=dmin;d<=dmax;d++){
    // generate (D,w) pairs, sort, unique, group by D
    vector<pair<uint32_t,int>> pairs;
#pragma omp parallel
    {
      vector<pair<uint32_t,int>> local;
      vector<uint32_t> exact;
      function<void(uint32_t,int,int)> expand=[&](uint32_t D,int need,int start){
        if(need==0){exact.push_back(D);return;}
        for(int i=start;i<=M-need;i++) if(!(D>>i&1)) expand(D|(1u<<i),need-1,i+1);
      };
#pragma omp for schedule(dynamic,16)
      for(size_t ci=0;ci<cand.size();ci++){
        auto&c=cand[ci];
        exact.clear();
        for(uint32_t cov:c.covers){
          int sz=__builtin_popcount(cov);
          if(sz<=d) expand(cov,d-sz,0);
        }
        sort(exact.begin(),exact.end());
        exact.erase(unique(exact.begin(),exact.end()),exact.end());
        for(uint32_t D:exact){
          int br=badR(D); if(br>Bmax) continue;
          int unc=0; for(uint32_t ed:c.edges) if(!(ed&D)) unc++;
          uint32_t h=D+0x9e3779b9u; h=(h^(h>>16))*0x85ebca6bu; h=(h^(h>>13))*0xc2b2ae35u; h^=h>>16;
          if(unc<=Bmax-br&&(int)(h%(uint32_t)shards)==shard) local.push_back({D,c.x});
        }
      }
#pragma omp critical
      pairs.insert(pairs.end(),local.begin(),local.end());
    }
    sort(pairs.begin(),pairs.end());
    pairs.erase(unique(pairs.begin(),pairs.end()),pairs.end());
    long long poolTot=0,poolMax=0; atomic<long long> nodes{0};
    atomic<int> found{0}; vector<int> foundSet;
    vector<pair<size_t,size_t>> groups;
    for(size_t pi=0;pi<pairs.size();){
      size_t pj=pi;
      while(pj<pairs.size()&&pairs[pj].first==pairs[pi].first)pj++;
      uint32_t h=pairs[pi].first+0x9e3779b9u; h=(h^(h>>16))*0x85ebca6bu; h=(h^(h>>13))*0xc2b2ae35u; h^=h>>16;
      if((int)(h%(uint32_t)shards)!=shard){pi=pj;continue;}
      groups.push_back({pi,pj});
      poolTot+=(long long)(pj-pi);
      poolMax=max(poolMax,(long long)(pj-pi));
      pi=pj;
    }
    size_t poolCount=groups.size();
#pragma omp parallel for schedule(dynamic,64)
    for(size_t gi=0;gi<groups.size();gi++){
      if(found.load()) continue;
      uint32_t D=pairs[groups[gi].first].first;
      vector<int> p;
      for(size_t t=groups[gi].first;t<groups[gi].second;t++)p.push_back(pairs[t].second);
      if((int)p.size()<d) continue;
      vector<int> R; for(int i=0;i<M;i++)if(!(D>>i&1))R.push_back(code[i]);
      vector<int> sel;
      function<void(int,int)> dfs=[&](int start,int curB){
        if(found.load())return;
        if((int)sel.size()==d){ if(curB<=Bmax){found=1;
#pragma omp critical
        {foundSet=R;foundSet.insert(foundSet.end(),sel.begin(),sel.end());}} return; }
        for(int i=start;i<=(int)p.size()-(d-(int)sel.size());i++){
          int w=p[i],add=0;
          for(size_t a=0;a<R.size()&&curB+add<=Bmax;a++)
            for(size_t b=a+1;b<R.size();b++) if(!rain(w,R[a],R[b]))add++;
          for(int u:sel)for(int z:R)if(!rain(w,u,z))add++;
          for(size_t a=0;a<sel.size();a++)for(size_t b=a+1;b<sel.size();b++)if(!rain(w,sel[a],sel[b]))add++;
          nodes++;
          if(curB+add<=Bmax){sel.push_back(w);dfs(i+1,curB+add);sel.pop_back();}
        }
      };
      dfs(0,badR(D));
    }
    cout<<"d="<<d<<" shard="<<shard<<"/"<<shards<<" pools="<<poolCount<<" poolTot="<<poolTot<<" poolMax="<<poolMax
        <<" dfsNodes="<<nodes.load()<<" found="<<found.load()<<"\n"; cout.flush();
    if(found.load()){
      sort(foundSet.begin(),foundSet.end());
      int B=0;for(size_t i=0;i<foundSet.size();i++)for(size_t j=i+1;j<foundSet.size();j++)
        for(size_t k=j+1;k<foundSet.size();k++)if(!rain(foundSet[i],foundSet[j],foundSet[k]))B++;
      cout<<"FOUND B="<<B<<" set:";
      for(int w:foundSet)cout<<" "<<w;
      cout<<"\n";
      if(B>Bmax)fail("found set B exceeds Bmax");
    }
  }
  return 0;
}
