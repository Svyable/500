#include <algorithm>
#include <random>
#include <iostream>
using namespace std;
int X[8][8],M[56],A[56],C[56][8];
void bump(int e,int d){
 int u=e/8,v=e%8; X[u][v]+=d;
 for(int i=0;i<56;i++)if((M[i]>>u&1)||(M[i]>>v&1)){
  A[i]+=d;if(!(M[i]>>u&1))C[i][u]+=d;
 }
}
int cost(int cap){
 int s=0;for(int i=0;i<56;i++){
  int loss=*max_element(C[i],C[i]+8);
  s+=max(0,A[i]-loss-cap);
 }
 return s;
}
int main(){
 mt19937 rng(31337);int r=0;
 for(int s=0;s<256;s++)if(__builtin_popcount(s)==3)M[r++]=s;
 auto pick=[&](){int e;do e=rng()%64;while(e/8==e%8);return e;};
 for(int t=0;t<400;t++){
  int n=21+2*(t%36),cap=(10*n-1)/19;
  int E[128];
  for(int i=0;i<n;i++)bump(E[i]=pick(),1);
  int f=cost(cap);
  for(int h=0;h<12000;h++){
   int i=rng()%n,b=pick();bump(E[i],-1);bump(b,1);int g=cost(cap);
   if(g<=f||rng()<rng.max()*exp((f-g)/(1.8*(1-h/12000.)+.05))){f=g;E[i]=b;}
   else{bump(b,-1);bump(E[i],1);}
   if(!f){cout<<n<<" "<<cap<<endl;for(int i=0;i<n;i++)cout<<E[i]<<" ";cout<<endl;return 0;}
  }
  for(int i=0;i<n;i++)bump(E[i],-1);
 }
 cout<<"no witness in 400 restarts"<<endl;
}
