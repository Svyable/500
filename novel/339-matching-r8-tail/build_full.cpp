#include <bits/stdc++.h>
using namespace std;
// Build full (8,25) LP base model S+P, non-threshold vars.
// Outputs binary arrays in $R8_SCRATCH/full_*.bin and vars list.
int main(){
 string base=getenv("R8_SCRATCH")?string(getenv("R8_SCRATCH"))+"/":"/tmp/r8-scratch/";
 const int N=25,R=8;
 vector<array<uint8_t,8>> vars;
 vector<int> varMask;
 vector<int> idxByMask(1<<25,-1); // 33M ints
 array<int,8> c;
 function<void(int,int)> gen=[&](int s,int d){
   if(d==R){
     bool thr=true; for(int i=0;i<R;i++) if(c[i]<3*i+2) thr=false;
     if(thr) return;
     int mask=0; array<uint8_t,8> e;
     for(int i=0;i<R;i++){mask|=1<<c[i]; e[i]=c[i];}
     idxByMask[mask]=(int)vars.size();
     vars.push_back(e); varMask.push_back(mask);
     return;
   }
   for(int v=s;v<N;v++){c[d]=v;gen(v+1,d+1);}
 };
 gen(0,0);
 cerr<<"vars "<<vars.size()<<"\n";
 struct Row{uint8_t kind; int a,b;}; // S: a=lo,b=hi coeff -1,+1 rhs0; P: a,b coeff1,1 rhs1
 vector<Row> rows; rows.reserve(6100000);
 // S rows
 for(int i=0;i<(int)vars.size();i++){
   auto e=vars[i];
   for(int k=0;k<R;k++){
     int v=e[k]+1;
     if(v>=N) continue;
     if(k+1<R && v>=e[k+1]) continue;
     // q = e with e[k]++
     bool thr=true;
     for(int j=0;j<R;j++){int qj=(j==k?v:e[j]); if(qj<3*j+2) thr=false;}
     if(thr) continue;
     int mask=varMask[i] ^ (1<<e[k]) ^ (1<<v);
     int j=idxByMask[mask];
     if(j<0){cerr<<"missing q\n";return 1;}
     rows.push_back({0,i,j});
   }
 }
 cerr<<"S rows "<<rows.size()<<"\n";
 // P rows canonical distinct
 set<pair<int,int>> pairs;
 function<void(int,int)> rec=[&](int s,int d){
   if(d==R){
     bool thr=true; for(int i=0;i<R;i++) if(c[i]<3*i+2) thr=false;
     if(thr) return;
     bool inC[25]={}; for(int i=0;i<R;i++) inC[c[i]]=true;
     int comp[17],m=0; for(int x=0;x<N;x++) if(!inC[x]) comp[m++]=x;
     int beta[8]; for(int i=0;i<R;i++) beta[i]=comp[2*i+1];
     thr=true; for(int i=0;i<R;i++) if(beta[i]<3*i+2) thr=false;
     if(thr) return;
     int maskC=0,maskB=0;
     for(int i=0;i<R;i++){maskC|=1<<c[i];maskB|=1<<beta[i];}
     int a=idxByMask[maskC], b=idxByMask[maskB];
     if(a<0||b<0){cerr<<"missing pair var\n";exit(1);}
     if(a>b) swap(a,b);
     pairs.insert({a,b});
     return;
   }
   for(int v=s;v<N;v++){c[d]=v;rec(v+1,d+1);}
 };
 rec(0,0);
 cerr<<"P rows "<<pairs.size()<<"\n";
 for(auto &pr:pairs) rows.push_back({1,pr.first,pr.second});
 cerr<<"total rows "<<rows.size()<<"\n";
 // write arrays
 auto write=[&](const string& path, const void* data, size_t bytes){
   FILE* f=fopen(path.c_str(),"wb"); if(!f){cerr<<"cannot write "<<path<<"\n";exit(1);} fwrite(data,1,bytes,f); fclose(f);
 };
 int nv=vars.size(), nr=rows.size();
 write(base+"full_meta.bin",&nv,4);
 FILE* f=fopen((base+"full_meta.bin").c_str(),"ab"); fwrite(&nr,4,1,f); fclose(f);
 // vars as uint8 nx8
 write(base+"full_vars.bin",vars.data(),vars.size()*8);
 vector<int> starts(nr+1); vector<int> index; index.reserve(2LL*nr);
 vector<double> value; value.reserve(2LL*nr);
 vector<double> rhs(nr); vector<uint8_t> kinds(nr);
 vector<int> rowA(nr),rowB(nr);
 for(int i=0;i<nr;i++){
   starts[i]=(int)index.size();
   kinds[i]=rows[i].kind; rowA[i]=rows[i].a; rowB[i]=rows[i].b;
   index.push_back(rows[i].a); index.push_back(rows[i].b);
   if(rows[i].kind==0){value.push_back(-1.0);value.push_back(1.0);rhs[i]=0.0;}
   else {value.push_back(1.0);value.push_back(1.0);rhs[i]=1.0;}
 }
 starts[nr]=(int)index.size();
 write(base+"full_starts.bin",starts.data(),starts.size()*4);
 write(base+"full_index.bin",index.data(),index.size()*4);
 write(base+"full_value.bin",value.data(),value.size()*8);
 write(base+"full_rhs.bin",rhs.data(),rhs.size()*8);
 write(base+"full_kinds.bin",kinds.data(),kinds.size());
 write(base+"full_rowA.bin",rowA.data(),rowA.size()*4);
 write(base+"full_rowB.bin",rowB.data(),rowB.size()*4);
 cerr<<"done nnz "<<index.size()<<"\n";
}
