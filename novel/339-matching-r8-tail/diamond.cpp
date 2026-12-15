#include <bits/stdc++.h>
using namespace std;
// Diamond cycle cancellation on S flow (integer weights D=4096 from coord).
// Preserves divergence exactly, hence dual bound exactly.
int main(){
 string base=getenv("R8_SCRATCH")?string(getenv("R8_SCRATCH"))+"/":"/tmp/r8-scratch/";
 int nv,nr; FILE* f=fopen((base+"full_meta.bin").c_str(),"rb");
 if(fread(&nv,4,1,f)!=1||fread(&nr,4,1,f)!=1) return 2; fclose(f);
 vector<array<uint8_t,8>> vars(nv);
 f=fopen((base+"full_vars.bin").c_str(),"rb"); if(fread(vars.data(),8,nv,f)!=(size_t)nv) return 2; fclose(f);
 vector<int> rowA(nr),rowB(nr); vector<uint8_t> kinds(nr);
 f=fopen((base+"full_rowA.bin").c_str(),"rb"); if(fread(rowA.data(),4,nr,f)!=(size_t)nr) return 2; fclose(f);
 f=fopen((base+"full_rowB.bin").c_str(),"rb"); if(fread(rowB.data(),4,nr,f)!=(size_t)nr) return 2; fclose(f);
 f=fopen((base+"full_kinds.bin").c_str(),"rb"); if(fread(kinds.data(),1,nr,f)!=(size_t)nr) return 2; fclose(f);
 // M cuts count
 int nm=0; { ifstream in(base+"cuts1.txt"); string line; while(getline(in,line)) nm++; }
 int NR=nr+nm;
 vector<long long> w(NR);
 f=fopen((base+"full_w_int.bin").c_str(),"rb"); if(fread(w.data(),8,NR,f)!=(size_t)NR){cerr<<"w read fail\n";return 2;} fclose(f);
 // edge index by (lo,k): S row where lo=rowA, hi=rowB, k = coord incremented
 vector<int> edgeIdx((size_t)nv*8,-1);
 vector<int> varIdxByMask(1<<25,-1);
 for(int i=0;i<nv;i++){int mask=0; for(int k=0;k<8;k++) mask|=1<<vars[i][k]; varIdxByMask[mask]=i;}
 for(int i=0;i<nr;i++) if(kinds[i]==0){
   int lo=rowA[i],hi=rowB[i],k=-1;
   for(int j=0;j<8;j++) if(vars[lo][j]!=vars[hi][j]) k=j;
   edgeIdx[(size_t)lo*8+k]=i;
 }
 auto nzS=[&](){ long long n=0; for(int i=0;i<nr;i++) if(kinds[i]==0&&w[i]>0)n++; return n; };
 cerr<<"initial S nz "<<nzS()<<" total nz "<<count_if(w.begin(),w.end(),[](long long v){return v>0;})<<"\n";
 // For each var e and coord pair i<j, diamond e -> e+i -> e+i+j and e -> e+j -> e+i+j
 // Push flow to branch i-first (a,b) from branch j-first (c,d): t=min(c,d), a+=t,b+=t,c-=t,d-=t
 // This zeroes c or d. Only if all 4 edges exist.
 for(int pass=0;pass<30;pass++){
   long long moves=0;
   for(int e=0;e<nv;e++){
     for(int i=0;i<8;i++){
       int ei=edgeIdx[(size_t)e*8+i]; if(ei<0) continue;
       int vi=rowB[ei];
       for(int j=i+1;j<8;j++){
         int ej=edgeIdx[(size_t)e*8+j]; if(ej<0) continue;
         int vj=rowB[ej];
         int eij1=edgeIdx[(size_t)vi*8+j]; if(eij1<0) continue;
         int eij2=edgeIdx[(size_t)vj*8+i]; if(eij2<0) continue;
         // branch i-first: ei, eij1 ; branch j-first: ej, eij2
         long long t=min(w[ej],w[eij2]);
         if(t>0){
           w[ei]+=t; w[eij1]+=t; w[ej]-=t; w[eij2]-=t; moves++;
         }
       }
     }
   }
   cerr<<"pass "<<pass<<" moves "<<moves<<" S nz "<<nzS()<<"\n";
   if(moves==0) break;
 }
 f=fopen((base+"full_w_sparse.bin").c_str(),"wb"); fwrite(w.data(),8,NR,f); fclose(f);
 cerr<<"saved, total nz "<<count_if(w.begin(),w.end(),[](long long v){return v>0;})<<"\n";
}
