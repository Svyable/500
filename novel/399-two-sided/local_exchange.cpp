// Exact local exchange audit of the inherited 31-word trifferent code.
// No global bound on T(10). Enumerates external candidates and deletion covers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
const vector<int>S={0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111};
const int N=59049; array<unsigned,3> P[N];
bool rainbow(int a,int b,int c){unsigned d1=0,d2=0,d3=0;for(int j=0;j<3;j++){d1|=P[a][j]&P[b][j];d2|=P[a][j]&P[c][j];d3|=P[b][j]&P[c][j];}return (d1|d2|d3)!=1023;}
int main(){for(int a=0;a<N;a++){int x=a;for(int i=0;i<10;i++){P[a][x%3]|=1u<<i;x/=3;}}
for(int i=0;i<31;i++)for(int j=i+1;j<31;j++)for(int k=j+1;k<31;k++)if(!rainbow(S[i],S[j],S[k]))return 2;
const int expected_eligible[]={0,0,32,100,408,978,2470};
const int expected_sets[]={0,0,27,723,9383,78051,462553};
const int expected_max[]={0,0,4,10,20,26,54};
const int expected_large[]={0,0,6,118,762,10203,71757};
for(int K=0;K<=6;K++){
 map<unsigned,vector<int>> pools;int eligible=0;
 for(int z=0;z<N;z++){if(binary_search(S.begin(),S.end(),z))continue;vector<unsigned>E;for(int i=0;i<31;i++)for(int j=i+1;j<31;j++)if(!rainbow(S[i],S[j],z))E.push_back((1u<<i)|(1u<<j));if(E.size()>size_t(30*K))continue;
 set<unsigned> covers;function<void(unsigned,int)> cover=[&](unsigned R,int r){for(unsigned e:E)if(!(R&e)){if(r<K){unsigned b=e&-e;cover(R|b,r+1);cover(R|(e^b),r+1);}return;}covers.insert(R);};cover(0,0);if(covers.empty())continue;eligible++;
 set<unsigned> exact;function<void(unsigned,int,int)> fill=[&](unsigned R,int r,int start){if(r==K){exact.insert(R);return;}for(int i=start;i<31;i++)if(!(R&(1u<<i)))fill(R|(1u<<i),r+1,i+1);};for(unsigned R:covers)fill(R,__builtin_popcount(R),0);for(unsigned R:exact)pools[R].push_back(z);
 }
 int maxpool=0,large=0;map<int,int> hist;for(auto &[R,L]:pools){maxpool=max(maxpool,(int)L.size());hist[L.size()]++;if((int)L.size()<=K)continue;large++;vector<int>Q;function<bool(int)> dfs=[&](int start){if((int)Q.size()==K+1)return true;for(int i=start;i<(int)L.size();i++){int a=L[i];bool ok=true;for(int b:Q)for(int j=0;j<31;j++)if(!(R&(1u<<j))&&!rainbow(a,b,S[j]))ok=false;for(int x=0;x<(int)Q.size();x++)for(int y=x+1;y<(int)Q.size();y++)if(!rainbow(a,Q[x],Q[y]))ok=false;if(ok){Q.push_back(a);if(dfs(i+1))return true;Q.pop_back();}}return false;};if(dfs(0)){cout<<"FOUND "<<K<<" "<<R<<" ";for(int a:Q)cout<<a<<",";cout<<endl;return 1;}}
 cout<<"K="<<K<<" eligible="<<eligible<<" deletion sets="<<pools.size()<<" maxpool="<<maxpool<<" count-viable="<<large<<" no improvement; histogram ";for(auto [a,b]:hist)cout<<a<<":"<<b<<" ";cout<<endl;
 if(eligible!=expected_eligible[K]||pools.size()!=size_t(expected_sets[K])||maxpool!=expected_max[K]||large!=expected_large[K])return 3;
}}
