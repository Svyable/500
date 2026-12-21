#include <algorithm>
#include <iostream>
#include <random>
using namespace std;
int X[8][8],S[56],hit[56],loss[56][8];
void bump(int e,int d){
 int i=e/8,j=e%8;X[i][j]+=d;
 for(int t=0;t<56;t++)if(S[t]>>i&1||S[t]>>j&1){
   hit[t]+=d;if(!(S[t]>>i&1))loss[t][i]+=d;
 }
}
int cost(int cap){
 int sum=0;
 for(int t=0;t<56;t++){
  int a=hit[t]-*max_element(loss[t],loss[t]+8)-cap;
  if(a>0)sum+=a*a;
 }
 return sum;
}
int main(){
 int k=0;for(int s=0;s<256;s++)if(__builtin_popcount(s)==3)S[k++]=s;
 mt19937 rnd(20261220);
 auto pick=[&](){int v;do v=rnd()%64;while(v/8==v%8);return v;};
 for(int trial=0;trial<1200;trial++){
  int g=1+rnd()%12,n=19*g+int(rnd()%19)-9, cap=(10*n-1)/19, E[256],p=0;
  if(trial%3){
    for(int i=0;i<3;i++)for(int j=0;j<3*g;j++)E[p++]=8*i+(i+1)%3;
    for(int i=3;i<8;i++)for(int j=i+1;j<8;j++)for(int h=0;h<g;h++)E[p++]=rnd()%2?8*i+j:8*j+i;
    shuffle(E,E+p,rnd);
  }
  for(int i=0;i<n;i++){if(i>=p||rnd()%9==0)E[i]=pick();bump(E[i],1);}
  int f=cost(cap);
  for(int h=0;h<8000&&f;h++){
    int i=rnd()%n,b=pick();bump(E[i],-1);bump(b,1);int q=cost(cap);
    if(q<=f||rnd()<rnd.max()*exp((f-q)/(.03+2.7*(1-h/8000.))))f=q,E[i]=b;
    else bump(b,-1),bump(E[i],1);
  }
  if(!f){cout<<"candidate "<<n<<" "<<cap<<endl;for(int i=0;i<n;i++)cout<<E[i]<<" ";cout<<endl;return 1;}
  for(int i=0;i<n;i++)bump(E[i],-1);
 }
 cout<<"1200 starts finished without strict counterexample"<<endl;
}
