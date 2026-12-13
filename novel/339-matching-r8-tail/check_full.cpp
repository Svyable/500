// Exact checker for the full (8,25,3) pair-inequality dual certificate.
//
// Certificate rows (weights are positive integers scaled by D):
//   S: lo var index, coordinate k; row x_hi - x_lo <= 0 where hi is lo with
//      coordinate k incremented by 1 (shift/monotonicity row).
//   P: witness var index c; row x_c + x_beta(c) <= 1 where beta(c) is every
//      second element of the complement of c (canonical pair row,
//      Bence-Muk arXiv:2612.17085 Lemma 4.2). Both c and beta(c) must be
//      non-threshold (not componentwise >= (2,5,8,...,23)).
//   M: three var indices; row x_a + x_b + x_c <= 2, a,b,c pairwise disjoint
//      (matching row).
// Variables are the non-threshold 8-subsets of [25] in lexicographic order.
// The checker recomputes, in exact int64 arithmetic,
//   B = R(w) + sum_e max(0, D - A_e(w))
// and verifies B equals the header value and B < D * bound (default bound
// 591262). By the certificate lemma (arXiv:2612.17085 Lemma 4.3), any
// left-shifted family F with no 3-matching then satisfies
// D|F| <= B < D*591262, hence |F| <= 591261.
//
// Usage: check_full cert_full.bin [bound]  (decompress cert_full.bin.gz first)
#include <bits/stdc++.h>
using namespace std;
[[noreturn]] void fail(const string& msg){ cerr<<"REJECT: "<<msg<<"\n"; exit(1); }
int main(int argc,char**argv){
 if(argc<2) fail("usage: check_full cert [bound]");
 long long bound = argc>2 ? atoll(argv[2]) : 591262LL;
 const int N=25,R=8;
 vector<array<uint8_t,8>> vars;
 unordered_map<int,int> idxByMask;
 idxByMask.reserve(2000000);
 array<int,8> c;
 function<void(int,int)> gen=[&](int s,int d){
   if(d==R){
     bool thr=true; for(int i=0;i<R;i++) if(c[i]<3*i+2) thr=false;
     if(thr) return;
     int mask=0; array<uint8_t,8> e;
     for(int i=0;i<R;i++){mask|=1<<c[i]; e[i]=(uint8_t)c[i];}
     idxByMask[mask]=(int)vars.size();
     vars.push_back(e);
     return;
   }
   for(int v=s;v<N;v++){c[d]=v;gen(v+1,d+1);}
 };
 gen(0,0);
 if((int)vars.size()!=961400) fail("variable count mismatch");
 FILE* gz=fopen(argv[1],"rb");
 if(!gz) fail("cannot open certificate");
 auto readExact=[&](void* buf,size_t n,const char* what){
   if(fread(buf,1,n,gz)!=n) fail(string("truncated ")+what);
 };
 unsigned char hdr[64]; readExact(hdr,64,"header");
 if(memcmp(hdr,"M339R8C1",8)!=0) fail("bad magic");
 auto get64=[&](int off){ long long v; memcpy(&v,hdr+off,8); return v; };
 long long D=get64(8), Bheader=get64(16), nS=get64(24), nP=get64(32), nM=get64(40);
 if(D<=0) fail("bad D");
 if(nS<0||nP<0||nM<0) fail("bad row counts");
 vector<long long> A(vars.size(),0);
 long long Rr=0;
 // S rows: uint32 lo, uint8 k, pad[3], int64 weight
 for(long long i=0;i<nS;i++){
   unsigned char rec[16]; readExact(rec,16,"S row");
   uint32_t lo; memcpy(&lo,rec,4); int k=rec[4]; long long w; memcpy(&w,rec+8,8);
   if(w<=0) fail("S weight not positive");
   if(lo>=vars.size()||k>=8) fail("S row out of range");
   auto hi=vars[lo];
   hi[k]++;
   for(int j=1;j<8;j++) if(hi[j-1]>=hi[j]) fail("S hi not increasing");
   if(hi[7]>=25) fail("S hi out of range");
   bool thr=true; for(int j=0;j<8;j++) if(hi[j]<3*j+2) thr=false;
   if(thr) fail("S hi threshold");
   int mask=0; for(int j=0;j<8;j++) mask|=1<<hi[j];
   auto it=idxByMask.find(mask);
   if(it==idxByMask.end()) fail("S hi not a variable");
   A[lo]-=w; A[it->second]+=w;
 }
 // P rows: uint32 c, uint32 pad, int64 weight
 for(long long i=0;i<nP;i++){
   unsigned char rec[16]; readExact(rec,16,"P row");
   uint32_t ci; memcpy(&ci,rec,4); long long w; memcpy(&w,rec+8,8);
   if(w<=0) fail("P weight not positive");
   if(ci>=vars.size()) fail("P row out of range");
   bool inC[25]={}; for(int j=0;j<8;j++) inC[vars[ci][j]]=true;
   int comp[17],m=0; for(int x=0;x<25;x++) if(!inC[x]) comp[m++]=x;
   int beta[8]; for(int j=0;j<8;j++) beta[j]=comp[2*j+1];
   bool thr=true; for(int j=0;j<8;j++) if(beta[j]<3*j+2) thr=false;
   if(thr) fail("P beta threshold");
   int mask=0; for(int j=0;j<8;j++) mask|=1<<beta[j];
   auto it=idxByMask.find(mask);
   if(it==idxByMask.end()) fail("P beta not a variable");
   A[ci]+=w; A[it->second]+=w; Rr+=w;
 }
 // M rows: uint32 a,b,c, int32 pad, int64 weight
 for(long long i=0;i<nM;i++){
   unsigned char rec[24]; readExact(rec,24,"M row");
   uint32_t ids[3]; memcpy(ids,rec,12); long long w; memcpy(&w,rec+16,8);
   if(w<=0) fail("M weight not positive");
   bool seen[25]={};
   for(int t=0;t<3;t++){
     if(ids[t]>=vars.size()) fail("M row out of range");
     for(int j=0;j<8;j++){
       int v=vars[ids[t]][j];
       if(seen[v]) fail("M edges not disjoint");
       seen[v]=true;
     }
     A[ids[t]]+=w;
   }
   Rr+=2*w;
 }
 // no trailing bytes
 unsigned char extra; if(fread(&extra,1,1,gz)!=0) fail("trailing bytes");
 fclose(gz);
 long long slack=0;
 for(size_t e=0;e<vars.size();e++) if(A[e]<D) slack+=D-A[e];
 long long B=Rr+slack;
 cout<<"vars "<<vars.size()<<" rows S="<<nS<<" P="<<nP<<" M="<<nM<<"\n";
 cout<<"D="<<D<<" R="<<Rr<<" slack="<<slack<<" B="<<B
     <<" bound="<<fixed<<setprecision(6)<<(double)B/(double)D<<"\n";
 if(B!=Bheader) fail("header B mismatch");
 if(!(B < D*bound)) fail("bound not below D*bound");
 cout<<"ACCEPT: B < D*"<<bound<<" (margin "<<(D*bound-B)<<" scaled units)\n";
 return 0;
}
