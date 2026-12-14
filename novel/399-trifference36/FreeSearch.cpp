// g++ -O3 -std=c++17 FreeSearch.cpp -o free && ./free 331 40000
#include <array>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
using W=array<int,3>;
W req(W a,W b){return {(a[1]&b[2])|(a[2]&b[1]),(a[0]&b[2])|(a[2]&b[0]),(a[0]&b[1])|(a[1]&b[0])};}
bool fail(W x,W y){return !((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2]));}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 mt19937 g(stoul(argv[1])); int steps=stoi(argv[2]);
 vector<W> all(177147);
 for(int i=0;i<177147;i++)for(int t=0,h=i;t<11;t++,h/=3)all[i][h%3]|=1<<t;
 W C[37]={},P[630];int best=9000,tab[37]={};
 for(int it=0;it<steps;it++){
  if(it%4000==0)for(auto &w:C)w=all[g()%all.size()];
  int cnt=0,h[37]={};
  for(int i=0;i<37;i++)for(int j=0;j<i;j++){
   W r=req(C[i],C[j]);
   for(int k=0;k<j;k++)if(fail(r,C[k]))cnt++,h[i]++,h[j]++,h[k]++;
  }
  if(cnt<best){
   best=cnt;cout<<it<<" "<<cnt<<endl;
   for(auto w:C){for(int j=0;j<11;j++)cout<<((w[0]>>j&1)?0:(w[1]>>j&1)?1:2);cout<<" ";}cout<<endl;
   if(!cnt)return 0;
  }
  int u=0,mx=-1;
  for(int i=0;i<37;i++)if(tab[i]<=it){int v=h[i]*6+g()%10;if(v>mx)mx=v,u=i;}
  tab[u]=it+4+g()%8;int n=0;
  for(int i=0;i<37;i++)if(i!=u)for(int j=0;j<i;j++)if(j!=u)P[n++]=req(C[i],C[j]);
  W win=C[u];int low=1000,r=0;
  for(int t=0;t<650;t++){
   W x=all[g()%all.size()];
   if(t<120){x=C[u];for(int k=0;k<=t%3;k++){int b=1<<(g()%11);for(auto &z:x)z&=~b;x[g()%3]|=b;}}
   if(x==C[u])continue;
   int score=0;for(int i=0;i<n&&score<=low;i++)score+=fail(x,P[i]);
   if(score<low)low=score,r=0;
   if(score==low&&g()%++r==0)win=x;
  }
  C[u]=win;
 }
}
