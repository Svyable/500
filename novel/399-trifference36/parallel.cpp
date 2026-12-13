#include<bits/stdc++.h>
using namespace std;
using W=array<int,3>;
W encode(string s){W w={};for(int i=0;i<11;i++)w[s[i]-48]|=1<<i;return w;}
W req(W a,W b){return {a[1]&b[2]|a[2]&b[1],a[0]&b[2]|a[2]&b[0],a[0]&b[1]|a[1]&b[0]};}
bool good(W r,W c){return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);}
int main(){
 string s;vector<string> H;for(int b=0;b<3;b++)for(int a=0;a<3;a++){
 string h;for(int x:{a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b})h+=char(48+(x+3)%3);
 H.push_back(h);
 }
 vector<string> V;
 for(int i=0;i<177147;i++){
 string w;for(int j=0,h=i;j<11;j++,h/=3)w+=char(48+h%3);
 V.push_back(w);}
 int mult;
 while(cin>>s>>mult){
 vector<W> C;for(auto a:H){C.push_back(encode(a));for(int i=0;i<11;i++)a[i]=48+(a[i]+s[i]-96)%3;if(a!=s)C.push_back(encode(a));}
 vector<W> F;for(int i=0;i<17;i++)for(int j=0;j<i;j++)F.push_back(req(C[i],C[j]));
 vector<string> names;vector<W>A;
 for(auto &w:V){W x=encode(w);bool ok=true;for(auto f:F)if(!good(f,x)){ok=false;break;}if(ok)A.push_back(x),names.push_back(w);}
 int n=A.size();cout<<s<<" "<<n<<endl;
 if(n>2048)return 2; if(!n)continue;
 using B=bitset<2048>;
 // Adjacency requires separation with each of the 17 fixed words.
 vector<B> g(n);B all;
 for(int i=0;i<n;i++){
 all.set(i);
 for(int j=0;j<i;j++){
 W r=req(A[i],A[j]);bool ok=true;
 for(auto c:C)if(!good(r,c)){ok=false;break;}
 if(ok)g[i].set(j),g[j].set(i);
 }}
 vector<int> st;long long nodes=0;
 auto search=[&](auto&& self,B P)->void{
 nodes++;int need=20-st.size();
 if(!need){for(auto i:st)cout<<names[i]<<endl;exit(1);}
 if(P.count()<need)return;
 int order[2048],m=0,color=0,bound=0;
 // Greedy independent color classes. A clique needs distinct colors.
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
 // Check triples involving the new vertex and a previous addition.
 for(int j:st){
 W r=req(A[i],A[j]);
 for(int k=Q._Find_first();k<n;k=Q._Find_next(k))if(!good(r,A[k]))Q.reset(k);
 if(Q.count()+1<need)break;
 }
 if(Q.count()+1>=need){st.push_back(i);self(self,Q);st.pop_back();}
 }
 };
 search(search,all);cout<<"done "<<s<<" "<<nodes<<endl;
 }}
