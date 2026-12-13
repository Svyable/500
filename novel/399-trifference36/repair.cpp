#include<bits/stdc++.h>
using namespace std;
using U=unsigned long long;
vector<U> edges;
unordered_map<U,vector<int>> total;
bool ok3(const string &a,const string &b,const string &c){
 for(int t=0;t<11;t++)if(a[t]!=b[t]&&a[t]!=c[t]&&b[t]!=c[t])return true;
 return false;
}
string word(int i){string w;for(int j=0;j<11;j++)w+=char(48+i%3),i/=3;return w;}
unordered_set<U> here;
void add(U d,int r){
 if(!here.insert(d).second) return;
 if(r)for(int i=0;i<36;i++)if(!(d>>i&1))add(d|(1ULL<<i),r-1);
}
void cover(U d,int r){
 for(auto e:edges)if(!(d&e)){
 if(!r)return;
 U a=e&-e;cover(d|a,r-1);cover(d|(e^a),r-1);return;}
 add(d,r);}
int main(){
 vector<string>C;string s;while(cin>>s)C.push_back(s); if(C.size()!=36)return 2;
 int best=7;
 for(int i=0;i<177147;i++){int h=i;string w;for(int j=0;j<11;j++)w+=char(48+h%3),h/=3;
 if(find(C.begin(),C.end(),w)!=C.end())continue;
 edges.clear();
 for(int j=0;j<36;j++)for(int k=0;k<j;k++){
 bool ok=false;for(int t=0;t<11;t++)if(C[j][t]!=C[k][t]&&w[t]!=C[j][t]&&w[t]!=C[k][t]){ok=true;break;}
 if(!ok)edges.push_back((1ULL<<j)|(1ULL<<k));}
 here.clear();cover(0,best);for(auto d:here)total[d].push_back(i);
 }
 int mx[8]={};for(auto [d,t]:total){int k=__builtin_popcountll(d);mx[k]=max(mx[k],int(t.size()));
 if(int(t.size())<=k)continue;
 vector<string> S;
 for(int j=0;j<36;j++)if(!(d>>j&1))S.push_back(C[j]);
 auto search=[&](auto&& self,int from)->void{
 if(S.size()==37){for(auto &w:S)cout<<w<<endl;exit(1);}
 for(int j=from;S.size()+t.size()-j>=37;j++){
 string w=word(t[j]);
 for(int a=0;a<int(S.size());a++)for(int b=0;b<a;b++)
 if(!ok3(S[a],S[b],w))goto next;
 S.push_back(w);self(self,j+1);S.pop_back();
 next:;}
 };
 search(search,0);}
 for(int i=0;i<=best;i++)cout<<i<<" "<<mx[i]<<endl;
}