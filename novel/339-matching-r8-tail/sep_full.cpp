#include <bits/stdc++.h>
using namespace std;
// usage: sep_full cap seed < x.bin (float64 per var) > cuts.txt (var index triples)
// Random star-tight partitions of [24] (0 in A, 1 in B) biased to small elements,
// plus local swap hill-climbing. Output violated triples sum>2+1e-7, diverse.
int main(int argc,char**argv){
 int cap=atoi(argv[1]); unsigned seed=atoi(argv[2]);
 string baseStr=getenv("R8_SCRATCH")?string(getenv("R8_SCRATCH"))+"/":"/tmp/r8-scratch/"; const char* base=baseStr.c_str();
 int nv,nr; FILE* f=fopen((string(base)+"full_meta.bin").c_str(),"rb"); fread(&nv,4,1,f); fread(&nr,4,1,f); fclose(f);
 vector<array<uint8_t,8>> vars(nv);
 f=fopen((string(base)+"full_vars.bin").c_str(),"rb"); fread(vars.data(),8,nv,f); fclose(f);
 vector<double> x(nv);
 size_t got=fread(x.data(),8,nv,stdin);
 if((int)got!=nv){cerr<<"x size "<<got<<" != "<<nv<<"\n";return 2;}
 vector<int> idxByMask(1<<24,-1);
 for(int i=0;i<nv;i++){
   int mask=0; bool in24=true;
   for(int k=0;k<8;k++){ if(vars[i][k]>=24) in24=false; else mask|=1<<vars[i][k]; }
   if(in24) idxByMask[mask]=i;
 }
 auto xmask=[&](int mask)->double{ int i=idxByMask[mask]; return i<0?0.0:x[i]; };
 mt19937 rng(seed);
 struct T{double s; int a,b,c;};
 vector<T> found;
 unordered_set<long long> seenTriple;
 // sampling weights decreasing in v
 double wgt[24]; for(int v=0;v<24;v++) wgt[v]=exp(-0.12*v);
 int trials=0;
 while((int)found.size()<cap*3 && trials<cap*200){
   trials++;
   // assign each v=2..23 to A/B/C with capacities 7,7,8, biased: random keys
   // simple: shuffle weighted order, fill A then B then C with prob proportional?
   vector<int> elems;
   for(int v=2;v<24;v++) elems.push_back(v);
   // weighted shuffle: key = -log(U)/w
   vector<pair<double,int>> keys;
   for(int v:elems){ double u=uniform_real_distribution<double>(1e-12,1.0)(rng); keys.push_back({-log(u)/wgt[v],v}); }
   sort(keys.begin(),keys.end());
   int part[24]; part[0]=0; part[1]=1;
   for(int i=0;i<22;i++){ int v=keys[i].second; part[v]=(i<7?0:(i<14?1:2)); }
   auto masks=[&](){ int m[3]={0,0,0}; for(int v=0;v<24;v++) m[part[v]]|=1<<v; return array<int,3>{m[0],m[1],m[2]}; };
   auto score=[&](){ auto m=masks(); return xmask(m[0])+xmask(m[1])+xmask(m[2]); };
   double best=score();
   // hill climb swaps (preserve 0 in A,1 in B: don't move 0,1)
   for(int iter=0;iter<60;iter++){
     int u=2+rng()%22, v=2+rng()%22;
     if(part[u]==part[v]) continue;
     swap(part[u],part[v]);
     double s=score();
     if(s>best+1e-12) best=s; else swap(part[u],part[v]);
   }
   if(best<=2+1e-7) continue;
   auto m=masks();
   int ids[3]={idxByMask[m[0]],idxByMask[m[1]],idxByMask[m[2]]};
   if(ids[0]<0||ids[1]<0||ids[2]<0) continue; // threshold part: x=0, sum<=2 anyway
   sort(ids,ids+3);
   long long key=((long long)ids[0]<<40)|((long long)ids[1]<<20)|ids[2];
   if(seenTriple.count(key)) continue;
   seenTriple.insert(key);
   found.push_back({best,ids[0],ids[1],ids[2]});
 }
 cerr<<"trials "<<trials<<" found "<<found.size()<<"\n";
 sort(found.begin(),found.end(),[](const T&a,const T&b){return a.s>b.s;});
 // diversity: share<2 heads
 unordered_set<long long> headpairs;
 auto kp=[](int a,int b){ if(a>b)swap(a,b); return ((long long)a<<32)|(unsigned)b; };
 int out=0;
 for(auto &t:found){
   if(out>=cap) break;
   if(headpairs.count(kp(t.a,t.b))||headpairs.count(kp(t.a,t.c))||headpairs.count(kp(t.b,t.c))) continue;
   headpairs.insert(kp(t.a,t.b));headpairs.insert(kp(t.a,t.c));headpairs.insert(kp(t.b,t.c));
   cout<<t.a<<" "<<t.b<<" "<<t.c<<" "<<setprecision(17)<<t.s<<"\n"; out++;
 }
 cerr<<"selected "<<out<<"\n";
}
