#include<bits/stdc++.h>
using namespace std;
using W=array<int,3>;
W req(W a,W b){return {a[1]&b[2]|a[2]&b[1],a[0]&b[2]|a[2]&b[0],a[0]&b[1]|a[1]&b[0]};}
bool good(W r,W c){return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);}
int main(){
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
 while(cin>>s>>mult)for(int skip:{1,3,4,5}){
 vector<W> C=H;
 for(int j=1;j<9;j++)if(j!=skip){
 W w={};for(int i=0;i<11;i++)for(int d=0;d<3;d++)if(H[j][d]>>i&1)w[(s[i]-48+d)%3]|=1<<i;
 C.push_back(w);}
 vector<W> F;for(int i=9;i<16;i++)for(int j=0;j<i;j++)F.push_back(req(C[i],C[j]));
 int cnt=0;
 vector<W> pool;
 for(auto &T:cosets)for(auto w:T){
 bool ok=true;for(auto r:F)if(!good(r,w)){ok=false;break;}
 if(ok)pool.push_back(w);}
 int cases=0,maximum=0;long long nodes=0;
 auto extend=[&](const vector<W>& A){
 int n=A.size();if(n>1024)exit(2);
 using B=bitset<1024>;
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
 nodes++;int need=15-st.size();
 if(!need){for(auto i:st)cout<<A[i][0]<<" "<<A[i][1]<<endl;exit(1);}
 if(P.count()<need)return;
 int order[1024],m=0,color=0,bound=0;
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
 for(int j:st){
 W r=req(A[i],A[j]);
 for(int k=Q._Find_first();k<n;k=Q._Find_next(k))if(!good(r,A[k]))Q.reset(k);
 if(Q.count()+1<need)break;
 }
 if(Q.count()+1>=need){st.push_back(i);self(self,Q);st.pop_back();}
 }
 };
 search(search,all);};
 for(auto &T:cosets){
 vector<W> P;
 for(auto w:T){
 bool ok=true;for(auto r:F)if(!good(r,w)){ok=false;break;}
 if(ok)P.push_back(w);}
 if(P.size()<6)continue;
 bool works=false;
 for(int m=0;m<(1<<P.size());m++)if(__builtin_popcount(m)==6){
 bool ok=true;for(int i=0;i<P.size()&&ok;i++)if(m>>i&1)for(int j=0;j<i&&ok;j++)if(m>>j&1)for(auto c:C)if(!good(req(P[i],P[j]),c)){ok=false;break;}
 if(ok){
 works=true;cases++;
 vector<W> Q=pool;
 for(int i=0;i<P.size();i++)if(m>>i&1){
 W x=P[i];
 Q.erase(remove_if(Q.begin(),Q.end(),[&](W y){
 W r=req(x,y);for(auto c:C)if(!good(r,c))return true;return false;}),Q.end());
 C.push_back(x);}
 maximum=max(maximum,int(Q.size()));
 if(Q.size()>=15)extend(Q);
 C.resize(16);
 }}
 cnt+=works;
 }
 cout<<s<<" "<<skip<<" "<<cnt<<" "<<cases<<" "<<maximum<<" "<<nodes<<endl;
 }}
