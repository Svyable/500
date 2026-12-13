// WalkSAT-style focused search for a 32-word trifferent code, length 10.
// Best found: 7 bad triples (certified in T10.lean). No 32-code claimed.
#include <bits/stdc++.h>
using namespace std;
int packw[59049];
inline int neqmask(int a,int b){int d=packw[a]^packw[b];return ((d>>1)|d)&0x55555;}
int main(int argc,char**argv){
 for(int w=0;w<59049;w++){int t=w,p=0;for(int i=0;i<10;i++){p|=(t%3)<<(2*i);t/=3;}packw[w]=p;}
 vector<int> code31={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111};
 int K=argc>1?atoi(argv[1]):32;
 mt19937 rng(20261213);
 int globalbest=1e9; vector<int>globalcode;
 for(int restart=0;restart<20;restart++){
  vector<int>code=code31; vector<char>in(59049,0);for(int w:code)in[w]=1;
  while((int)code.size()<K){int w=rng()%59049;if(!in[w]){in[w]=1;code.push_back(w);}}
  if(restart>=10){ // perturb code31 by random swaps
    for(int s=0;s<5;s++){int idx=rng()%K;int w=rng()%59049;if(!in[w]){in[code[idx]]=0;in[w]=1;code[idx]=w;}}
  }
  vector<int>tabu(59049,0);
  auto badtriples=[&](){vector<array<int,3>>bt;int M[40][40];for(int i=0;i<K;i++)for(int j=0;j<K;j++)M[i][j]=neqmask(code[i],code[j]);
    for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)for(int k=j+1;k<K;k++)if((neqmask(code[k],code[i])&neqmask(code[k],code[j])&M[i][j])==0)bt.push_back({i,j,k});return bt;};
  int best=1e9;vector<int>bestcode=code;
  for(int iter=0;iter<300;iter++){
   auto bt=badtriples(); int cur=bt.size();
   if(cur<best){best=cur;bestcode=code;cerr<<"restart "<<restart<<" iter "<<iter<<" bad "<<cur<<"\n";}
   if(cur==0)break;
   auto trip=bt[rng()%bt.size()];
   int idx=trip[rng()%3];
   int M[40][40];for(int i=0;i<K;i++)for(int j=0;j<K;j++)M[i][j]=neqmask(code[i],code[j]);
   int bestw=-1,bestc=1e9; vector<int>ties;
   for(int w=0;w<59049;w++){if(in[w])continue;
     int aw[40];for(int i=0;i<K;i++)aw[i]=neqmask(w,code[i]);
     int s=0;for(int i=0;i<K;i++)if(i!=idx)for(int j=i+1;j<K;j++)if(j!=idx)if((aw[i]&aw[j]&M[i][j])==0){s++;if(s>bestc)goto next;}
     if(tabu[w]>iter && s>=best) { /* tabu unless aspiration */ }
     else if(s<bestc){bestc=s;ties={w};}
     else if(s==bestc)ties.push_back(w);
     next:;
   }
   if(ties.empty())break;
   int w=ties[rng()%ties.size()];
   tabu[code[idx]]=iter+20+rng()%20;
   in[code[idx]]=0;in[w]=1;code[idx]=w;
  }
  cout<<"K="<<K<<" restart="<<restart<<" bestbad="<<best<<" code:";sort(bestcode.begin(),bestcode.end());for(int w:bestcode)cout<<" "<<w;cout<<"\n"<<flush;
  if(best<globalbest){globalbest=best;globalcode=bestcode;}
  if(globalbest==0)break;
 }
 cout<<"GLOBAL K="<<K<<" bestbad="<<globalbest<<" code:";sort(globalcode.begin(),globalcode.end());for(int w:globalcode)cout<<" "<<w;cout<<"\n";
}
