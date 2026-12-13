#include <bits/stdc++.h>
using namespace std;
// usage: pairs_min H > kept_pairs.txt  (pattern indices, lex combinations(range(17+H),H))
// Enumerate canonical pair heads, drop threshold-head pairs, prune dominated rows.
int H;
int main(int argc,char**argv){
 H=atoi(argv[1]); int U=17+H;
 vector<array<int,8>> P;
 function<void(int,int,array<int,8>&)> gen=[&](int s,int d,array<int,8>&cur){
   if(d==H){P.push_back(cur);return;}
   for(int v=s;v<U;v++){cur[d]=v;gen(v+1,d+1,cur);}
 };
 array<int,8> cur{}; gen(0,0,cur);
 unordered_map<long long,int> idx;
 for(int i=0;i<(int)P.size();i++){ long long key=0; for(int k=0;k<H;k++) key=key*25+P[i][k]; idx[key]=i; }
 auto headIdx=[&](const int* e){ long long key=0; for(int k=0;k<H;k++) key=key*25+e[k]; return idx[key]; };
 auto isThrHead=[&](int i){ for(int k=0;k<H;k++) if(P[i][k]<3*k+2) return false; return true; };
 set<pair<int,int>> pairs;
 int c[8];
 function<void(int,int)> rec=[&](int s,int d){
   if(d==8){
     bool thr=true; for(int i=0;i<8;i++) if(c[i]<3*i+2) thr=false;
     if(thr) return;
     bool inC[25]={}; for(int i=0;i<8;i++) inC[c[i]]=true;
     int comp[17],m=0; for(int x=0;x<25;x++) if(!inC[x]) comp[m++]=x;
     int beta[8]; for(int i=0;i<8;i++) beta[i]=comp[2*i+1];
     thr=true; for(int i=0;i<8;i++) if(beta[i]<3*i+2) thr=false;
     if(thr) return;
     int a=headIdx(c), b=headIdx(beta);
     if(a>b) swap(a,b);
     pairs.insert({a,b});
     return;
   }
   for(int v=s;v<25;v++){c[d]=v;rec(v+1,d+1);}
 };
 rec(0,0);
 cerr<<"canonical pairs "<<pairs.size()<<"\n";
 vector<pair<int,int>> cand;
 for(auto &pr:pairs) if(!isThrHead(pr.first)&&!isThrHead(pr.second)) cand.push_back(pr);
 cerr<<"nonthr pairs "<<cand.size()<<"\n";
 sort(cand.begin(),cand.end(),[&](auto &x,auto &y){
   int sx=0,sy=0; for(int k=0;k<H;k++){sx+=P[x.first][k]+P[x.second][k];sy+=P[y.first][k]+P[y.second][k];}
   return sx<sy;
 });
 vector<pair<int,int>> kept;
 auto dom=[&](int a,int b){ for(int k=0;k<H;k++) if(P[a][k]>P[b][k]) return false; return true; };
 for(auto &pr:cand){
   bool dominated=false;
   for(auto &kp:kept){
     if((dom(kp.first,pr.first)&&dom(kp.second,pr.second))||(dom(kp.first,pr.second)&&dom(kp.second,pr.first))){dominated=true;break;}
   }
   if(!dominated) kept.push_back(pr);
 }
 cerr<<"kept minimal "<<kept.size()<<"\n";
 for(auto &pr:kept) cout<<pr.first<<" "<<pr.second<<"\n";
}
