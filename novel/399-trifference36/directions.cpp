#include<bits/stdc++.h>
using namespace std;
using W=array<int,3>;
W need(W a,W b){return {a[1]&b[2]|a[2]&b[1],a[0]&b[2]|a[2]&b[0],a[0]&b[1]|a[1]&b[0]};}
bool hit(W r,W c){return (r[0]&c[0])|(r[1]&c[1])|(r[2]&c[2]);}
using Block=array<W,9>;
bool fits(W x, const Block&A,const Block&B){
 for(auto a:A){auto r=need(x,a);for(auto b:B)if(!hit(r,b))return false;}
 return true;
}
int main(){
 for(int a=1;a<=8;a++)for(int b=1;b<=a;b++)for(int c=1;c<=b;c++)for(int d=1;d<=c;d++){
 int z=11-a-b-c-d;if(z<0)continue;
 vector<int> g;for(int i:{0,1,2,3,4})g.insert(g.end(),array<int,5>{a,b,c,d,z}[i],i);
 vector<Block> V;vector<int> reps;map<int,int> types;
 for(int n=0;n<19683;n++){
 Block T={};
 for(int t=0;t<9;t++){
 int u=t%3,v=t/3,m=n;
 int f[]={u,v,u+v,u+3-v,0};
 for(int j=0;j<11;j++){
 int x=0;if(j!=0&&j!=a)x=m%3,m/=3;
 T[t][(x+f[g[j]])%3]|=1<<j;}}
 if(n){
 bool ok=true;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(!hit(need(V[0][i],V[0][j]),T[0]))ok=false;
 if(!ok)continue;
 int key=177147;
 for(auto w:T)for(int sign:{1,2}){
 int k=0;
 for(int i=0;i<5;i++)for(int s=0;s<3;s++)for(int j=0;j<11;j++)if(g[j]==i&&(w[(s*sign)%3]>>j&1))k=3*k+s;
 key=min(key,k);}
 if(!types.count(key))reps.push_back(V.size());
 types[key]++;
 }
 V.push_back(T);}
 long long seeds=0;map<int,int>hist;
 for(int i:reps){
 vector<int> J;
 for(int j=1;j<V.size();j++)if(j!=i && fits(V[j][0],V[0],V[i])){
 // A translate outside two full blocks must pass both repeated-block tests too.
 bool ok=true;for(int k=0;k<9;k++)for(int l=0;l<k;l++)if(!hit(need(V[i][k],V[i][l]),V[j][0]))ok=false;
 if(ok)J.push_back(j);}
 for(int j:J){
 seeds++;int count=0;
 for(int k:J)if(k!=j&&fits(V[k][0],V[0],V[j])&&fits(V[k][0],V[i],V[j])){
 bool ok=true;for(int r=0;r<9;r++)for(int s=0;s<r;s++)if(!hit(need(V[j][r],V[j][s]),V[k][0]))ok=false;
 count+=ok;}
 hist[count]++;}
 }
 cout<<a<<b<<c<<d<<"+"<<z<<" "<<V.size()-1<<" "<<reps.size()<<" "<<seeds<<" :";for(auto [k,v]:hist)cout<<" "<<k<<"="<<v;cout<<endl;
 }}
