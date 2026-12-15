#include <bits/stdc++.h>
using namespace std;
// usage: sep_part H cap < x_full_patterns.txt
// Enumerate partitions of [3H] into 3 H-sets, output violated triples (pattern indices in lex combinations(range(17+H),H))
// sorted by violation desc, greedy diversity: skip if shares >=2 heads with a selected triple (unless cap small)
int H;
vector<int> patIdx; // by mask over 25 bits? use unordered_map for H<=7 masks over 21 bits array
int main(int argc,char**argv){
 H=atoi(argv[1]); int cap=atoi(argv[2]);
 int U=17+H;
 vector<array<int,8>> P;
 vector<int> comb(H); iota(comb.begin(),comb.end(),0);
 // generate lex combinations
 function<void(int,int,array<int,8>&)> gen=[&](int start,int d,array<int,8>&cur){
   if(d==H){P.push_back(cur);return;}
   for(int v=start;v<U;v++){cur[d]=v;gen(v+1,d+1,cur);}
 };
 array<int,8> cur{}; gen(0,0,cur);
 vector<double> x(P.size());
 for(size_t i=0;i<P.size();i++) if(!(cin>>x[i])) return 2;
 int M=3*H;
 vector<int> idxByMask(1<<M,-1);
 for(size_t i=0;i<P.size();i++){
   if(P[i][H-1]>=M) continue;
   int mask=0; for(int k=0;k<H;k++) mask|=1<<P[i][k];
   idxByMask[mask]=(int)i;
 }
 struct T{double s; int a,b,c; int cs;};
 vector<T> viol;
 int full=(1<<M)-1;
 // enumerate A containing 0, B containing smallest remaining
 vector<int> elems(M); iota(elems.begin(),elems.end(),0);
 // combinations via recursion
 function<void(int,int,int,int)> recB, recA;
 // iterative over submasks containing 0 with popcount H: use Gosper on M-1 bits
 auto submasks_with_first=[&](int universe,int first,int need,auto&& cb){
   // choose need-1 from universe bits excluding first
   vector<int> bits;
   for(int v=0;v<M;v++) if((universe>>v&1)&&v!=first) bits.push_back(v);
   int n=bits.size(), k=need-1;
   if(k<0||k>n) return;
   vector<int> c(k); iota(c.begin(),c.end(),0);
   while(true){
     int mask=1<<first; for(int i:c) mask|=1<<bits[i];
     cb(mask);
     int i=k-1; while(i>=0&&c[i]==n-k+i) i--;
     if(i<0) break;
     c[i]++; for(int j=i+1;j<k;j++) c[j]=c[j-1]+1;
   }
 };
 submasks_with_first(full,0,H,[&](int A){
   if(A&2) return; // 0 and 1 in same head: not tight at the 2-star, skip
   int rem=full^A; int first=__builtin_ctz(rem);
   double xa=x[idxByMask[A]];
   submasks_with_first(rem,first,H,[&](int B){
     int C=rem^B;
     double s=xa+x[idxByMask[B]]+x[idxByMask[C]];
     if(s>2+1e-7){int cs=0; for(int k=0;k<H;k++) cs+=P[idxByMask[A]][k]+P[idxByMask[B]][k]+P[idxByMask[C]][k];
     viol.push_back({s,idxByMask[A],idxByMask[B],idxByMask[C],cs});}
   });
 });
 sort(viol.begin(),viol.end(),[](const T&a,const T&b){ if(a.s!=b.s) return a.s>b.s; return a.cs<b.cs;});
 cerr<<"violated partitions "<<viol.size()<<(viol.empty()?"":" max=")<< (viol.empty()?0:viol[0].s)<<"\n";
 vector<T> sel;
 unordered_set<long long> headpairs;
 auto keypair=[](int a,int b){ if(a>b) swap(a,b); return ((long long)a<<32)|(unsigned)b; };
 for(auto &t:viol){
   if((int)sel.size()>=cap) break;
   if(headpairs.count(keypair(t.a,t.b))||headpairs.count(keypair(t.a,t.c))||headpairs.count(keypair(t.b,t.c))) continue;
   sel.push_back(t);
   headpairs.insert(keypair(t.a,t.b));headpairs.insert(keypair(t.a,t.c));headpairs.insert(keypair(t.b,t.c));
 }
 // if diversity too strict, fill with top remaining
 if((int)sel.size()<cap){
   for(auto &t:viol){ if((int)sel.size()>=cap)break; if(sel.size()>20000) break;
     bool dup=false; for(auto&u:sel) if(t.a==u.a&&t.b==u.b&&t.c==u.c) dup=true;
     if(!dup) sel.push_back(t);
   }
 }
 for(auto&t:sel){int ids[]={t.a,t.b,t.c};sort(ids,ids+3);cout<<ids[0]<<" "<<ids[1]<<" "<<ids[2]<<" "<<setprecision(17)<<t.s<<"\n";}
 cerr<<"selected "<<sel.size()<<"\n";
}
