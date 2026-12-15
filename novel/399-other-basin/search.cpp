// Focused tabu/WalkSAT local search for a 32-word length-10 trifferent code.
// B = #bad triples (no rainbow coordinate). Bitset move evaluation:
// for word i, coord t, pairs (j,k) classified by r' = rainbow count off t;
// flipping digit to d' makes pair rainbow at t iff {dig_jt,dig_kt} are the
// two symbols != d'. Exact B delta via popcount; shaped energy tie-break.
#include <bits/stdc++.h>
using namespace std;
const int N=10,M=32,W=59049;
int pow3_[N+1];
mt19937_64 rng;
using BS = bitset<512>;
int pairTable[32][32];
inline int pairIdx(int j,int k){ return pairTable[j][k]; }
inline int typeIdx(int x,int y){ if(x>y)swap(x,y); return x*3+y; } // 0,1,2,4,5,8 used

struct State{
  int dig[M][N];
  int word[M];
  uint8_t R[M][M][M];
  int8_t sole[M][M][M]; // coord if R==1 else -1
  BS Rset[M][4];   // pairs (j,k) by min(R,3)
  BS Sole[M][N];   // pairs where sole rainbow coord = t
  BS Rain[M][N];   // pairs where coord t rainbow
  BS PairType[N][9];
  int B=0;
  vector<int> badList; int posInBad[M][M][M];
  void badAdd(int i,int j,int k){
    int id=(i<<10)|(j<<5)|k; posInBad[i][j][k]=(int)badList.size(); badList.push_back(id);
  }
  void badRemove(int i,int j,int k){
    int p=posInBad[i][j][k]; int last=badList.back(); badList[p]=last; badList.pop_back();
    posInBad[last>>10][(last>>5)&31][last&31]=p; posInBad[i][j][k]=-1;
  }
  static bool rainAt(int a,int b,int c){ return a!=b&&b!=c&&a!=c; }
  void init(const vector<int>& code){
    for(int i=0;i<M;i++){ word[i]=code[i]; int x=code[i]; for(int t=0;t<N;t++){dig[i][t]=x%3;x/=3;} }
    for(int i=0;i<M;i++){for(int c=0;c<4;c++)Rset[i][c].reset(); for(int t=0;t<N;t++){Sole[i][t].reset();Rain[i][t].reset();}}
    for(int t=0;t<N;t++)for(int y=0;y<9;y++)PairType[t][y].reset();
    for(int t=0;t<N;t++)for(int j=0;j<M;j++)for(int k=j+1;k<M;k++)
      PairType[t][typeIdx(dig[j][t],dig[k][t])].set(pairIdx(j,k));
    B=0; badList.clear();
    for(int i=0;i<M;i++)for(int j=0;j<M;j++)for(int k=0;k<M;k++){posInBad[i][j][k]=-1;R[i][j][k]=0;sole[i][j][k]=-1;}
    for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)for(int k=j+1;k<M;k++){
      int r=0,sc=-1;
      for(int t=0;t<N;t++) if(rainAt(dig[i][t],dig[j][t],dig[k][t])){r++;sc=t;}
      int idx[3]={i,j,k};
      for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){
        R[idx[a]][idx[b]][idx[c]]=(uint8_t)r;
        sole[idx[a]][idx[b]][idx[c]]=(r==1?(int8_t)sc:(int8_t)-1);
      }
      if(r==0){B++;badAdd(i,j,k);}
      for(int a=0;a<3;a++){
        int m=idx[a],u=idx[(a+1)%3],v=idx[(a+2)%3];
        Rset[m][min(r,3)].set(pairIdx(u,v));
        for(int t=0;t<N;t++) if(rainAt(dig[i][t],dig[j][t],dig[k][t])) Rain[m][t].set(pairIdx(u,v));
        if(r==1) Sole[m][sc].set(pairIdx(u,v));
      }
    }
  }
  int badFromScratch() const {
    int b=0;
    for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)for(int k=j+1;k<M;k++){
      bool ok=false; for(int t=0;t<N;t++) if(rainAt(dig[i][t],dig[j][t],dig[k][t])){ok=true;break;}
      if(!ok)b++;
    }
    return b;
  }
  // delta B and shaped delta E for flipping dig[i][t] to dnew
  pair<int,double> evalMove(int i,int t,int dnew) const {
    static const double wgt[4]={6.0,1.0,0.5,0.25};
    BS cat0 = Rset[i][0] | Sole[i][t];
    BS cat1 = (Rset[i][1] & ~Sole[i][t]) | (Rset[i][2] & Rain[i][t]);
    BS cat2 = (Rset[i][2] & ~Rain[i][t]) | (Rset[i][3] & Rain[i][t]);
    int others[2],o=0; for(int s=0;s<3;s++) if(s!=dnew) others[o++]=s;
    BS rainNew = PairType[t][typeIdx(others[0],others[1])];
    int bNew = (int)(cat0 & ~rainNew).count();
    int bCur = (int)Rset[i][0].count();
    double eNew=0;
    const BS* cats[3]={&cat0,&cat1,&cat2};
    for(int c=0;c<3;c++){
      int withR=(int)(*cats[c] & rainNew).count();
      int tot=(int)cats[c]->count();
      eNew += wgt[c+1]*withR + wgt[c]*(tot-withR);
    }
    double eCur=0; for(int c=0;c<4;c++) eCur+=wgt[c]*(double)Rset[i][c].count();
    return {bNew-bCur, eNew-eCur};
  }
  // both alternatives at (i,t): returns array indexed by dnew (current digit unused)
  array<pair<int,double>,3> evalBoth(int i,int t) const {
    static const double wgt[4]={6.0,1.0,0.5,0.25};
    BS cat0 = Rset[i][0] | Sole[i][t];
    BS cat1 = (Rset[i][1] & ~Sole[i][t]) | (Rset[i][2] & Rain[i][t]);
    BS cat2 = (Rset[i][2] & ~Rain[i][t]) | (Rset[i][3] & Rain[i][t]);
    int bCur=(int)Rset[i][0].count();
    double eCur=0; for(int c=0;c<4;c++)eCur+=wgt[c]*(double)Rset[i][c].count();
    array<pair<int,double>,3> out;
    const BS* cats[3]={&cat0,&cat1,&cat2};
    int catTot[3]; for(int c=0;c<3;c++)catTot[c]=(int)cats[c]->count();
    for(int dnew=0;dnew<3;dnew++){
      int others[2],o=0; for(int ss=0;ss<3;ss++)if(ss!=dnew)others[o++]=ss;
      BS rainNew=PairType[t][typeIdx(others[0],others[1])];
      int bNew=(int)(cat0 & ~rainNew).count();
      double eNew=0;
      for(int c=0;c<3;c++){int withR=(int)(*cats[c]&rainNew).count();
        eNew+=wgt[c+1]*withR+wgt[c]*(catTot[c]-withR);}
      out[dnew]={bNew-bCur,eNew-eCur};
    }
    return out;
  }
  void flip(int i,int t,int dnew){
    int dold=dig[i][t]; if(dold==dnew)return;
    for(int j=0;j<M;j++) if(j!=i) for(int k=j+1;k<M;k++) if(k!=i){
      bool ro=rainAt(dold,dig[j][t],dig[k][t]);
      bool rn=rainAt(dnew,dig[j][t],dig[k][t]);
      if(ro==rn) continue;
      int a=min({i,j,k}), c=max({i,j,k}), b=i+j+k-a-c;
      int oldR=R[i][j][k];
      int newR=oldR-(ro?1:0)+(rn?1:0);
      int oldSole=sole[i][j][k];
      int newSole=-1;
      if(newR==1){
        if(rn) newSole=t;
        else { // sole elsewhere: find it (rprime==1)
          for(int s=0;s<N;s++) if(s!=t && rainAt(dig[i][s],dig[j][s],dig[k][s])){newSole=s;break;}
        }
      }
      int idx[3]={i,j,k};
      for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
        R[idx[x]][idx[y]][idx[z]]=(uint8_t)newR;
        sole[idx[x]][idx[y]][idx[z]]=(int8_t)newSole;
      }
      if(oldR==0 && newR>0){B--;badRemove(a,b,c);}
      if(oldR>0 && newR==0){B++;badAdd(a,b,c);}
      for(int x=0;x<3;x++){
        int m=idx[x],u=idx[(x+1)%3],v=idx[(x+2)%3]; int pi=pairIdx(u,v);
        Rset[m][min(oldR,3)].reset(pi); Rset[m][min(newR,3)].set(pi);
        if(rn) Rain[m][t].set(pi); else Rain[m][t].reset(pi);
        if(oldSole>=0) Sole[m][oldSole].reset(pi);
        if(newSole>=0) Sole[m][newSole].set(pi);
      }
    }
    for(int j=0;j<M;j++) if(j!=i){
      int pi=pairIdx(i,j);
      PairType[t][typeIdx(dold,dig[j][t])].reset(pi);
      PairType[t][typeIdx(dnew,dig[j][t])].set(pi);
    }
    dig[i][t]=dnew;
    word[i]+= (dnew-dold)*pow3_[t];
  }
  vector<int> code() const { return vector<int>(word,word+M); }
};


int main(int argc,char**argv){
  pow3_[0]=1; for(int i=1;i<=N;i++)pow3_[i]=pow3_[i-1]*3;
  uint64_t seed=argc>1?strtoull(argv[1],0,10):1;
  int seconds=argc>2?atoi(argv[2]):60;
  rng.seed(seed);
  {int idx=0; for(int j=0;j<32;j++)for(int k=0;k<32;k++)pairTable[j][k]=-1;
   for(int j=0;j<32;j++)for(int k=j+1;k<32;k++){pairTable[j][k]=pairTable[k][j]=idx++;}}
  vector<int> code31={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111};
  vector<char> inSeed(W,0); for(int w:code31)inSeed[w]=1;
  auto inter=[&](const vector<int>& c){int s=0;for(int w:c)s+=inSeed[w];return s;};
  auto t0=chrono::steady_clock::now();
  auto elapsed=[&](){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-t0).count();};
  // self-test
  {
    vector<int> c; for(int i=0;i<M;i++)c.push_back(rng()%W);
    State st; st.init(c);
    if(st.B!=st.badFromScratch()){cerr<<"INIT B MISMATCH\n";return 1;}
    for(int trial=0;trial<200;trial++){
      int i=rng()%M,t=rng()%N,d=rng()%3;
      auto both=st.evalBoth(i,t); auto [dB,dE]=both[d];
      int Bold=st.B; st.flip(i,t,d);
      if(st.B!=Bold+dB || st.B!=st.badFromScratch()){cerr<<"MOVE MISMATCH\n";return 1;}
    }
    cerr<<"self-test PASS\n";
  }
  long long totalSteps=0;
  function<pair<int,vector<int>>(vector<int>,int)> runSegment=[&](vector<int> code,int maxStall){
    for(int i=0;i<M;i++)for(int j=0;j<i;j++)while(code[i]==code[j])code[i]=rng()%W;
    State st; st.init(code);
    int bestLocal=st.B; vector<int> bestLocalCode=st.code();
    int tabu[M][N][3]={}; int stall=0; long long step=0;
    while(stall<maxStall && st.B>0 && elapsed()<seconds){
      step++; totalSteps++;
      if(st.badList.empty())break;
      int id=st.badList[rng()%st.badList.size()];
      int tri[3]={id>>10,(id>>5)&31,id&31};
      struct Move{int i,t,d,dB;double score;};
      Move best{-1,-1,-1,0,1e18}; Move moves[60]; int nm=0;
      for(int a=0;a<3;a++){int i=tri[a];
        for(int t=0;t<N;t++){auto both=st.evalBoth(i,t);
          for(int d=0;d<3;d++) if(d!=st.dig[i][t]){
            auto [dB,dE]=both[d];
            double score=dB*20.0+dE+(rng()%1000)/500.0;
            if(tabu[i][t][d]>step && st.B+dB>=bestLocal)score+=1000.0;
            moves[nm]={i,t,d,dB,score}; if(score<best.score)best=moves[nm]; nm++;
          }}}
      Move mv = (rng()%100<8)? moves[rng()%nm] : best;
      int dold=st.dig[mv.i][mv.t];
      int newWord=st.word[mv.i]+(mv.d-dold)*pow3_[mv.t];
      bool dup=false; for(int i=0;i<M;i++)if(i!=mv.i&&st.word[i]==newWord)dup=true;
      if(dup){tabu[mv.i][mv.t][mv.d]=step+50; stall++; continue;}
      st.flip(mv.i,mv.t,mv.d);
      tabu[mv.i][mv.t][dold]=step+12+(rng()%30);
      if(st.B<bestLocal){bestLocal=st.B;bestLocalCode=st.code();stall=0;}else stall++;
    }
    return make_pair(bestLocal,bestLocalCode);
  };
  int globalBest=1e9,globalFar=1e9; vector<int> globalCode,globalFarCode;
  vector<pair<int,vector<int>>> pool;
  long long restarts=0;
  auto record=[&](int B,vector<int> code,const char* tag){
    int in=inter(code);
    if(B<globalBest){globalBest=B;globalCode=code;sort(globalCode.begin(),globalCode.end());
      cerr<<"t="<<elapsed()<<" "<<tag<<" GLOBAL B="<<B<<" inter="<<in<<" code:";
      for(int w:globalCode)cerr<<" "<<w;
      cerr<<"\n";}
    if(in<=23&&B<globalFar){globalFar=B;globalFarCode=code;sort(globalFarCode.begin(),globalFarCode.end());
      cerr<<"t="<<elapsed()<<" "<<tag<<" FAR B="<<B<<" inter="<<in<<" code:";
      for(int w:globalFarCode)cerr<<" "<<w;
      cerr<<"\n";}
    if(B<=24){pool.push_back({B,code}); if(pool.size()>40)pool.erase(pool.begin());}
  };
  while(elapsed()<seconds && globalBest>0){
    restarts++;
    vector<int> code; int mode=restarts%8;
    if(mode<=4){code=code31;code.push_back(24850);int q=3+rng()%14;
      for(int s=0;s<q;s++)code[rng()%M]=rng()%W;}
    else if(mode==5){vector<int> pA,pB,pC;for(int i=0;i<18;i++){pA.push_back(rng()%81);pB.push_back(rng()%27);pC.push_back(rng()%27);}
      for(int i=0;i<M;i++)code.push_back(pA[rng()%18]+81*pB[rng()%18]+2187*pC[rng()%18]);}
    else if(mode==6 && !pool.empty()){ // crossover two pool codes: union then greedy delete to 32 by bad involvement
      auto A=pool[rng()%pool.size()].second; auto Bc=pool[rng()%pool.size()].second;
      vector<int> uni=A; for(int w:Bc)if(find(uni.begin(),uni.end(),w)==uni.end())uni.push_back(w);
      while((int)uni.size()>M){
        int worst=-1,worstBad=-1;
        for(int i=0;i<(int)uni.size();i++){int bad=0;
          for(int j=0;j<(int)uni.size();j++)if(j!=i)for(int k=j+1;k<(int)uni.size();k++)if(k!=i){
            bool ok=false;int a=uni[i],b=uni[j],c=uni[k];
            for(int t=0;t<N;t++){int da=(a/pow3_[t])%3,db=(b/pow3_[t])%3,dc=(c/pow3_[t])%3;
              if(da!=db&&db!=dc&&da!=dc){ok=true;break;}}
            if(!ok)bad++;}
          if(bad>worstBad){worstBad=bad;worst=i;}}
        uni.erase(uni.begin()+worst);
      }
      code=uni;
    }
    else {code.assign(M,0);
      for(int p=0;p<N;p++){vector<int> col;for(int s=0;s<3;s++)for(int tt=0;tt<(s==2?10:11);tt++)col.push_back(s);
        shuffle(col.begin(),col.end(),rng);for(int i=0;i<M;i++)code[i]+=col[i]*pow3_[p];}}
    auto [B,bestCode]=runSegment(code,7000);
    record(B,bestCode,"seg");
    // ILS around this best if promising
    int ils=0;
    while(B<=24 && ils<14 && elapsed()<seconds && globalBest>0){
      ils++;
      vector<int> pert=bestCode;
      int kind=rng()%3;
      if(kind==0){int q=1+rng()%5; for(int s=0;s<q;s++)pert[rng()%M]=rng()%W;}
      else if(kind==1){int q=3+rng()%18; for(int s=0;s<q;s++){int i=rng()%M,t=rng()%N;
        int d=(pert[i]/pow3_[t])%3; int nd=(d+1+rng()%2)%3; pert[i]+=(nd-d)*pow3_[t];}}
      else {int q=1+rng()%3; for(int s=0;s<q;s++){int i=rng()%M; pert[i]=code31[rng()%31];}}
      auto [B2,code2]=runSegment(pert,5000);
      record(B2,code2,"ils");
      if(B2<=B){B=B2;bestCode=code2;}
    }
  }
  cout<<"BEST B="<<globalBest<<" inter="<<inter(globalCode)<<" restarts="<<restarts<<" steps="<<totalSteps<<"\ncode:";
  for(int w:globalCode)cout<<" "<<w;
  cout<<"\n";
  cout<<"BESTFAR B="<<globalFar<<" inter="<<(globalFarCode.empty()?-1:inter(globalFarCode))<<"\ncode:";
  for(int w:globalFarCode)cout<<" "<<w;
  cout<<"\n";
  return 0;
}
