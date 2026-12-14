#include<bits/stdc++.h>
using namespace std;
using W=array<int,3>;
W req(W a,W b){return {a[1]&b[2]|a[2]&b[1],a[0]&b[2]|a[2]&b[0],a[0]&b[1]|a[1]&b[0]};}
bool good(W r,W c){return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);}
int main(int argc,char **argv){
 if(argc!=2 || string(argv[1])!="55") return 4;
 const int first=5, second=5;
 const int seed=9+first;
 vector<W> H;vector<array<W,9>> cosets;
 for(int v=0;v<19683;v++){
 array<W,9> T={};
 for(int b=0;b<3;b++)for(int a=0;a<3;a++){
 int i=0,x=v;
 for(int d:{a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b}){
 int y=0;if(i!=0&&i!=3)y=x%3,x/=3;
 T[3*b+a][(d+y+3)%3]|=1<<i;i++;}
 }
 if(!v){H.assign(T.begin(),T.end());continue;}
 bool ok=true;for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(!good(req(H[i],H[j]),T[0]))ok=false;
 if(ok)cosets.push_back(T);
 }
 assert(cosets.size()==5712);
 string s;int mult;
 // Normalize the omissions under translations in F3^2.
 vector<int> masks;
 for(int m=0;m<512;m++)if(__builtin_popcount(m)==9-first){
 int best=m;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++){
 int t=0;for(int j=0;j<9;j++)if(m>>j&1)t|=1<<((j%3+a)%3+3*((j/3+b)%3));
 best=min(best,t);}
 if(m==best)masks.push_back(m);}
 assert(masks.size()==14);
 while(cin>>s>>mult)for(int skip:masks){
 vector<W> C=H;
 for(int j=0;j<9;j++)if(!(skip>>j&1)){
 W w={};for(int i=0;i<11;i++)for(int d=0;d<3;d++)if(H[j][d]>>i&1)w[(s[i]-48+d)%3]|=1<<i;
 C.push_back(w);}
 vector<W> F;for(int i=9;i<seed;i++)for(int j=0;j<i;j++)F.push_back(req(C[i],C[j]));
 int cnt=0;
 vector<W> pool;
 vector<int> cl; for(auto &T:cosets)for(auto w:T){
 bool ok=true;for(auto r:F)if(!good(r,w)){ok=false;break;}
 if(ok)pool.push_back(w),cl.push_back(&T-&cosets[0]);}
 int cases=0,maximum=0;long long nodes=0,thirds=0;int peak=0;
 auto extend=[&](const vector<W>& A){
 int n=A.size();if(n>2048)exit(2);
 using B=bitset<2048>;
 vector<B> g(n);B all;
 for(int i=0;i<n;i++){
 all.set(i);
 for(int j=0;j<i;j++){
 W r=req(A[i],A[j]);bool ok=true;
 for(auto c:C)if(!good(r,c)){ok=false;break;}
 if(ok)g[i].set(j),g[j].set(i);
 }}
 vector<int> st;
 auto search=[&](auto&& self,B P)->void{
 nodes++;int need=13-st.size();
 if(!need){
 auto print=[](W w){for(int k=0;k<11;k++)cout<<((w[0]>>k&1)?0:(w[1]>>k&1)?1:2);cout<<endl;};
 for(auto w:C)print(w);
 for(auto i:st)print(A[i]);
 exit(1);}
 if(P.count()<need)return;
 int order[2048],m=0,color=0,bound=0;
 // Prefix color classes upper-bound clique size.
 B U=P;
 while(U.any()){
 B L=U;color++;if(color==need)bound=m;
 while(L.any()){
 int i=L._Find_first();L.reset(i);U.reset(i);L&=~g[i];order[m++]=i;
 }}
 if(color<need)return;
 while(m>bound){
 int i=order[--m];P.reset(i);B Q=P&g[i];
 if(Q.count()+1<need)continue;
 // Every new pair must separate from each earlier addition.
 for(int j:st){
 W r=req(A[i],A[j]);
 for(int k=Q._Find_first();k<n;k=Q._Find_next(k))if(!good(r,A[k]))Q.reset(k);
 if(Q.count()+1<need)break;
 }
 if(Q.count()+1>=need){st.push_back(i);self(self,Q);st.pop_back();}
 }
 };
 search(search,all);};
 // The pool is indexed in coset order. Cache the constraints shared
 // by all possible subsets of each class.
 using Mask=bitset<16384>;
 if(pool.size()>16384){cerr<<pool.size()<<endl;return 3;}
 for(auto &T:cosets){
 vector<W> P;
 for(auto w:T){
 bool ok=true;for(auto r:F)if(!good(r,w)){ok=false;break;}
 if(ok)P.push_back(w);}
 int n=P.size();if(n<second)continue;
 vector<int> subsets;
 for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==second){
 bool ok=true;for(int i=0;i<n&&ok;i++)if(m>>i&1)for(int j=0;j<i&&ok;j++)if(m>>j&1)for(auto c:C)if(!good(req(P[i],P[j]),c)){ok=false;break;}
 if(ok)subsets.push_back(m);}
 if(subsets.empty())continue;
 cnt++;
 Mask single[9],pairOK[9][9];
 for(int i=0;i<n;i++){
 for(int k=0;k<pool.size();k++){
 W r=req(P[i],pool[k]);bool ok=true;
 for(auto c:C)if(!good(r,c)){ok=false;break;}
 if(ok)single[i].set(k);}
 for(int j=0;j<i;j++){
 W r=req(P[i],P[j]);
 for(int k=0;k<pool.size();k++)if(good(r,pool[k]))pairOK[i][j].set(k);
 }}
 for(int m:subsets){
 cases++;Mask R;R.set();
 for(int i=0;i<n;i++)if(m>>i&1){
 R&=single[i];C.push_back(P[i]);
 for(int j=0;j<i;j++)if(m>>j&1)R&=pairOK[i][j];}
 maximum=max(maximum,int(R.count()));
 if(R.count()>=18){
 // Enumerate a third five-subset in an additional coset.
 vector<W> Q;vector<pair<int,int>> runs;
 int start=0,last=-1;
 for(int k=R._Find_first();k<pool.size();k=R._Find_next(k)){
 if(cl[k]!=last){
 if(Q.size()-start>=5)runs.emplace_back(start,Q.size());
 last=cl[k];start=Q.size();}
 Q.push_back(pool[k]);}
 if(Q.size()-start>=5)runs.emplace_back(start,Q.size());
 for(auto [lo,hi]:runs){
 int N=hi-lo;
 // The internal triples are translates of anchor triples.
 int adj[9]={};
 for(int i=0;i<N;i++)for(int j=0;j<i;j++){
 W r=req(Q[lo+i],Q[lo+j]);bool ok=true;
 for(auto c:C)if(!good(r,c)){ok=false;break;}
 if(ok)adj[i]|=1<<j;}
 for(int pick=0;pick<(1<<N);pick++)if(__builtin_popcount(pick)==5){
 bool ok=true;
 for(int i=0;i<N;i++)if((pick>>i&1) && (pick&((1<<i)-1)&~adj[i])){ok=false;break;}
 if(!ok)continue;
 thirds++;
 vector<W> Z=Q;
 for(int i=0;i<N;i++)if(pick>>i&1){
 W w=Q[lo+i];
 Z.erase(remove_if(Z.begin(),Z.end(),[&](W x){
 W r=req(w,x);for(auto c:C)if(!good(r,c))return true;return false;}),Z.end());
 C.push_back(w);}
 peak=max(peak,int(Z.size()));
 if(Z.size()>=13)extend(Z);
 C.resize(19);
 }
 }}
 C.resize(seed);}
 }
 cout<<s<<" "<<skip<<" "<<cnt<<" "<<cases<<" "<<maximum<<" "<<thirds<<" "<<peak<<" "<<nodes<<endl;
 }}
