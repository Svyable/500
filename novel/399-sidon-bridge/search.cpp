// LNS search for 32-word length-10 set with B<=1 bad triples.
// Destroy d words from a known near-code, pool = words with crossBad<=3 vs core,
// anneal subset swaps minimizing total B exactly (incremental contributions).
#include <bits/stdc++.h>
using namespace std;
const int N=10,W=59049;
int dig_[W][N]; int mask_[W][3];
inline bool rain(int a,int b,int c){
  return ((mask_[a][0]&mask_[b][1]&mask_[c][2])|(mask_[a][0]&mask_[b][2]&mask_[c][1])
        | (mask_[a][1]&mask_[b][0]&mask_[c][2])|(mask_[a][1]&mask_[b][2]&mask_[c][0])
        | (mask_[a][2]&mask_[b][0]&mask_[c][1])|(mask_[a][2]&mask_[b][1]&mask_[c][0]))!=0;
}
int badCount(const vector<int>& c){int B=0;int m=c.size();
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++)if(!rain(c[i],c[j],c[k]))B++;
  return B;}
int main(int argc,char**argv){
  for(int w=0;w<W;w++){int x=w;for(int i=0;i<N;i++){dig_[w][i]=x%3;x/=3;mask_[w][dig_[w][i]]|=1<<i;}}
  uint64_t seed=argc>1?strtoull(argv[1],0,10):1;
  int seconds=argc>2?atoi(argv[2]):300;
  mt19937_64 rng(seed);
  vector<vector<int>> archive={
   {243,4237,4424,5522,6795,9061,10385,13725,17206,18328,21770,21990,25561,27044,27654,28920,32490,33639,34559,35472,38458,40405,41690,42472,44466,47920,49186,50667,54085,54120,56063,56868},
   {360,2536,4067,5169,5207,6795,10762,12344,13608,15991,16820,19337,20852,22593,26137,27845,28677,31690,32490,34089,35112,38098,39168,40891,42815,43746,47678,49016,50910,55055,55711,57345},
   {234,2869,5765,6921,8818,10555,11228,11804,12253,13608,16946,21003,21194,22116,24607,25895,27413,29154,34091,35112,39223,40405,44349,47802,47920,48908,49185,50307,53410,54570,56423,57345},
   {0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111,24850},
  };
  // B3 one-word improvements to B2 found in analysis
  {auto c=archive[1]; c[1]=39712; sort(c.begin(),c.end()); archive.push_back(c);}
  {auto c=archive[1]; c[9]=39802; sort(c.begin(),c.end()); archive.push_back(c);}
  for(auto&c:archive) cerr<<"archive B="<<badCount(c)<<"\n";
  auto t0=chrono::steady_clock::now();
  auto elapsed=[&](){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-t0).count();};
  int globalBest=99; vector<int> globalCode;
  long long iters=0, annealSteps=0;
  vector<int> cross(W);
  while(elapsed()<seconds){
    iters++;
    auto base=archive[rng()%archive.size()];
    int d=8+(rng()%9); // 8..16
    // deletion: bias to bad-involved
    vector<int> badInv;
    for(int i=0;i<32;i++)for(int j=i+1;j<32;j++)for(int k=j+1;k<32;k++)
      if(!rain(base[i],base[j],base[k])){badInv.push_back(i);badInv.push_back(j);badInv.push_back(k);}
    sort(badInv.begin(),badInv.end()); badInv.erase(unique(badInv.begin(),badInv.end()),badInv.end());
    vector<int> idx(32); iota(idx.begin(),idx.end(),0); shuffle(idx.begin(),idx.end(),rng);
    vector<char> del(32,0); int nd=0;
    for(int i:badInv) if(rng()%100<70 && nd<d){del[i]=1;nd++;}
    for(int i:idx){ if(nd>=d)break; if(!del[i]){del[i]=1;nd++;} }
    vector<int> core,deleted;
    for(int i=0;i<32;i++)(del[i]?deleted:core).push_back(base[i]);
    int coreB=badCount(core);
    if(coreB>2) continue;
    // crossBad for all x via enumerating bad x per core pair
    fill(cross.begin(),cross.end(),0);
    vector<char> inCore(W,0); for(int w:core)inCore[w]=1;
    for(int ii=0;ii<(int)core.size();ii++)for(int jj=ii+1;jj<(int)core.size();jj++){
      int a=core[ii],b=core[jj];
      // enumerate x with no rainbow coord vs a,b: per coord allowed digits
      int allow[N][3],na[N];
      for(int t=0;t<N;t++){
        if(dig_[a][t]==dig_[b][t]){allow[t][0]=0;allow[t][1]=1;allow[t][2]=2;na[t]=3;}
        else {int third=3-dig_[a][t]-dig_[b][t];int q=0;for(int s=0;s<3;s++)if(s!=third)allow[t][q++]=s;na[t]=2;}
      }
      // iterate product
      int pos[N]={0};
      while(true){
        int x=0,mult=1; for(int t=0;t<N;t++){x+=allow[t][pos[t]]*mult;mult*=3;}
        cross[x]++;
        int t=0; while(t<N){pos[t]++; if(pos[t]<na[t])break; pos[t]=0;t++;}
        if(t==N)break;
      }
    }
    int poolCap = (d<=10?2:3);
    vector<int> pool;
    for(int x=0;x<W;x++) if(!inCore[x] && cross[x]<=poolCap) pool.push_back(x);
    if((int)pool.size()<d) continue;
    unordered_map<int,int> poolIdx; for(int i=0;i<(int)pool.size();i++)poolIdx[pool[i]]=i;
    // contribution of candidate x given chosen set (excluding x itself if present)
    auto contrib=[&](int x,const vector<int>& chosen,int skipPos)->int{
      int c=cross[x];
      for(int i=0;i<(int)chosen.size();i++){ if(i==skipPos)continue; int y=chosen[i];
        for(int z:core) if(!rain(x,y,z))c++;
        for(int j=i+1;j<(int)chosen.size();j++){ if(j==skipPos)continue; if(!rain(x,y,chosen[j]))c++; }
      }
      return c;
    };
    // several anneal restarts per core
    for(int restart=0;restart<3 && elapsed()<seconds;restart++){
      vector<int> chosen;
      if(restart==0){ chosen=deleted; }
      else { auto p=pool; shuffle(p.begin(),p.end(),rng); chosen.assign(p.begin(),p.begin()+d); }
      // ensure chosen in pool (deleted may exceed cap if coreB... cross<=B-base<=8; if not, replace)
      vector<char> inChosen(W,0);
      for(int i=0;i<d;i++){ if(poolIdx.find(chosen[i])==poolIdx.end()||inChosen[chosen[i]]){
          int x; do{x=pool[rng()%pool.size()];}while(inChosen[x]); chosen[i]=x; } inChosen[chosen[i]]=1; }
      vector<int> full=core; for(int x:chosen)full.push_back(x);
      int curB=badCount(full);
      int bestB=curB; vector<int> bestChosen=chosen;
      int steps=4000;
      for(int step=0;step<steps;step++){
        annealSteps++;
        int outPos=rng()%d;
        int inX=pool[rng()%pool.size()];
        if(inChosen[inX]) continue;
        int outX=chosen[outPos];
        int delta=contrib(inX,chosen,outPos)-contrib(outX,chosen,outPos);
        double temp=0.35*(1.0-(double)step/steps)+0.02;
        if(delta<=0 || uniform_real_distribution<double>(0,1)(rng)<exp(-delta/temp)){
          chosen[outPos]=inX; inChosen[outX]=0; inChosen[inX]=1; curB+=delta;
          if(curB<bestB){bestB=curB;bestChosen=chosen;}
          if(curB<=1)break;
        }
      }
      // verify
      full=core; for(int x:bestChosen)full.push_back(x);
      int vB=badCount(full);
      if(vB!=bestB){cerr<<"MISMATCH "<<vB<<" vs "<<bestB<<"\n";return 1;}
      if(vB<globalBest || (vB==2 && rng()%20==0)){
        sort(full.begin(),full.end());
        cerr<<"t="<<elapsed()<<" iter="<<iters<<" d="<<d<<" coreB="<<coreB<<" pool="<<pool.size()
            <<" B="<<vB<<" code:"; for(int w:full)cerr<<" "<<w; cerr<<"\n";
        if(vB<globalBest){globalBest=vB;globalCode=full;}
        if(vB<=2 && archive.size()<60) archive.push_back(full);
        if(vB<=1){cout<<"FOUND B="<<vB<<" code:";for(int w:full)cout<<" "<<w;cout<<"\n";return 0;}
      }
    }
  }
  cout<<"BEST B="<<globalBest<<" iters="<<iters<<" annealSteps="<<annealSteps<<" archive="<<archive.size()<<"\ncode:";
  for(int w:globalCode)cout<<" "<<w;
  cout<<"\n";
  return 0;
}
