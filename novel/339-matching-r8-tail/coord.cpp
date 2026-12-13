#include <bits/stdc++.h>
using namespace std;
// Coordinate descent on scaled integer dual bound
// B(w)=sum rhs_i w_i + sum_e max(0,D-A_e), w>=0 integer
// usage: coord D passes [rowlimit_topk]
int main(int argc,char**argv){
 long long D=atoll(argv[1]); int passes=atoi(argv[2]);
 long long topk = argc>3?atoll(argv[3]):0;
 string base=getenv("R8_SCRATCH")?string(getenv("R8_SCRATCH"))+"/":"/tmp/r8-scratch/";
 int nv,nr; FILE* f=fopen((base+"full_meta.bin").c_str(),"rb");
 if(fread(&nv,4,1,f)!=1||fread(&nr,4,1,f)!=1) return 2; fclose(f);
 vector<int> rowA(nr),rowB(nr); vector<uint8_t> kinds(nr);
 f=fopen((base+"full_rowA.bin").c_str(),"rb"); if(fread(rowA.data(),4,nr,f)!=(size_t)nr) return 2; fclose(f);
 f=fopen((base+"full_rowB.bin").c_str(),"rb"); if(fread(rowB.data(),4,nr,f)!=(size_t)nr) return 2; fclose(f);
 f=fopen((base+"full_kinds.bin").c_str(),"rb"); if(fread(kinds.data(),1,nr,f)!=(size_t)nr) return 2; fclose(f);
 // M cuts from cuts1.txt
 vector<array<int,3>> cuts;
 { ifstream in(base+"cuts1.txt"); int a,b,c; double s; while(in>>a>>b>>c>>s) cuts.push_back({a,b,c}); }
 int NR=nr+cuts.size();
 vector<double> rd(NR);
 // rowdual npy: header 128 bytes? parse: magic \x93NUMPY, header len at offset 8 (uint16)
 f=fopen((base+"full_rowdual.npy").c_str(),"rb");
 unsigned char hdr[10]; if(fread(hdr,1,10,f)!=10) return 2;
 int hlen=hdr[8]|(hdr[9]<<8); fseek(f,10+hlen,SEEK_SET);
 if(fread(rd.data(),8,NR,f)!=(size_t)NR){cerr<<"rowdual read fail\n";return 2;} fclose(f);
 vector<long long> w(NR);
 for(int i=0;i<NR;i++) w[i]=llround(-rd[i]*(double)D);
 if(topk>0 && topk<NR){
   vector<int> idx(NR); iota(idx.begin(),idx.end(),0);
   nth_element(idx.begin(),idx.begin()+topk,idx.end(),[&](int a,int b){return w[a]>w[b];});
   vector<char> keep(NR,0);
   for(long long i=0;i<topk;i++) keep[idx[i]]=1;
   // always keep M rows
   for(int i=nr;i<NR;i++) keep[i]=1;
   for(int i=0;i<NR;i++) if(!keep[i]) w[i]=0;
   cerr<<"restricted to top "<<topk<<" + M rows\n";
 }
 vector<long long> A(nv,0);
 long long Rr=0;
 auto rowVars=[&](int i,int* vs,int* cs,int& rhs,int& m){
   if(i<nr){ m=2; vs[0]=rowA[i]; vs[1]=rowB[i];
     if(kinds[i]==0){cs[0]=-1;cs[1]=1;rhs=0;} else {cs[0]=1;cs[1]=1;rhs=1;}
   } else { m=3; auto &ct=cuts[i-nr]; vs[0]=ct[0];vs[1]=ct[1];vs[2]=ct[2]; cs[0]=cs[1]=cs[2]=1; rhs=2; }
 };
 for(int i=0;i<NR;i++) if(w[i]){
   int vs[3],cs[3],rhs,m; rowVars(i,vs,cs,rhs,m);
   Rr+=rhs*w[i];
   for(int j=0;j<m;j++) A[vs[j]]+=cs[j]*w[i];
 }
 auto slackSum=[&](){ long long s=0; for(int e=0;e<nv;e++) if(A[e]<D) s+=D-A[e]; return s; };
 long long B=Rr+slackSum();
 cerr<<"D="<<D<<" initial B="<<B<<" bound="<<(double)B/D<<" excess="<<(double)(B-D*591261LL)/D
     <<" nz="<<count_if(w.begin(),w.end(),[](long long v){return v>0;})<<"\n";
 vector<int> order(NR); iota(order.begin(),order.end(),0);
 mt19937 rng(12345);
 for(int pass=0;pass<passes;pass++){
   shuffle(order.begin(),order.end(),rng);
   long long improved=0; int moves=0;
   for(int ii=0;ii<NR;ii++){
     int i=order[ii];
     if(topk>0 && i<nr && w[i]==0){
       // still allow activation? No: restricted support only.
       // But w[i]==0 could be kept row rounded to 0; skip is fine approx.
       continue;
     }
     int vs[3],cs[3],rhs,m; rowVars(i,vs,cs,rhs,m);
     // candidate t values
     long long cand[16]; int nc=0;
     cand[nc++]=0; cand[nc++]=-w[i];
     for(int j=0;j<m;j++){
       long long bp = cs[j]>0 ? (D-A[vs[j]]) : (A[vs[j]]-D);
       cand[nc++]=bp-1; cand[nc++]=bp; cand[nc++]=bp+1;
     }
     long long bestDelta=0,bestT=0;
     for(int ci=0;ci<nc;ci++){
       long long t=cand[ci];
       if(t<-w[i]) continue;
       long long delta=rhs*t;
       for(int j=0;j<m;j++){
         long long a=A[vs[j]];
         delta += max(0LL,D-(a+cs[j]*t)) - max(0LL,D-a);
       }
       if(delta<bestDelta){bestDelta=delta;bestT=t;}
     }
     if(bestT!=0){
       w[i]+=bestT; B+=bestDelta; improved-=bestDelta; moves++;
       for(int j=0;j<m;j++) A[vs[j]]+=cs[j]*bestT;
     }
   }
   cerr<<"pass "<<pass<<" B="<<B<<" bound="<<(double)B/D<<" excess="<<(double)(B-D*591261LL)/D
       <<" improved="<<improved<<" moves="<<moves
       <<" nz="<<count_if(w.begin(),w.end(),[](long long v){return v>0;})<<"\n";
   if(B < D*591262LL){ cerr<<"CERTIFICATE BOUND REACHED B < D*591262\n"; break; }
   if(improved==0){ cerr<<"coordinate optimum\n"; break; }
 }
 // save w
 f=fopen((base+"full_w_int.bin").c_str(),"wb"); fwrite(w.data(),8,NR,f); fclose(f);
 cerr<<"saved w, B="<<B<<"\n";
}
