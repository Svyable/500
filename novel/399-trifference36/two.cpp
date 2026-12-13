#include<bits/stdc++.h>
using namespace std;
int main(){string a;vector<string>C;while(cin>>a)C.push_back(a); if(C.size()!=36)return 2;
for(int mask=1;mask<16;mask++)if(__builtin_popcount(mask)==2){
vector<string> V;
for(int i=0;i<177147;i++){int h=i;string w;for(int j=0;j<11;j++)w+=char(48+h%3),h/=3;
for(int j=0;j<36;j++)if(mask>>j/9&1)for(int k=0;k<j;k++)if(mask>>k/9&1){
bool ok=false;for(int t=0;t<11;t++)if(C[j][t]!=C[k][t]&&w[t]!=C[j][t]&&w[t]!=C[k][t]){ok=true;break;}if(!ok)goto fail;}
V.push_back(w);fail:;}
int n=V.size();if(n>256)return 2;vector<bitset<256>> G(n);bitset<256> P;
for(int i=0;i<n;i++){P.set(i);for(int j=0;j<i;j++){
for(int k=0;k<36;k++)if(mask>>k/9&1){
bool ok=false;for(int t=0;t<11;t++)if(V[i][t]!=V[j][t]&&V[i][t]!=C[k][t]&&V[j][t]!=C[k][t])ok=true;
if(!ok)goto skip;}
G[i].set(j);G[j].set(i);skip:;}}
vector<int> st;long long nodes=0;
auto rec=[&](auto&& self,bitset<256> R)->void{
nodes++;if(st.size()==19){for(int i:st)cout<<V[i]<<endl;exit(1);}
while(st.size()+R.count()>=19){int i=R._Find_first();R.reset(i);auto Q=R&G[i];
for(int j:st)for(int k=Q._Find_first();k<n;k=Q._Find_next(k)){
bool ok=false;for(int t=0;t<11;t++)if(V[i][t]!=V[j][t]&&V[i][t]!=V[k][t]&&V[j][t]!=V[k][t]){ok=true;break;}
if(!ok)Q.reset(k);}
st.push_back(i);self(self,Q);st.pop_back();}};
rec(rec,P);cout<<mask<<" "<<n<<" "<<nodes<<endl;}}
