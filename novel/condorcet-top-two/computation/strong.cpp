#include <bits/stdc++.h>
using namespace std;
constexpr int N=56,H=128;
using Row=array<double,N+1>;
int u[N],v[N],K[N][5],mask[N];
Row base[63],b[N][5];
long long nodes,leaves;
const double eps=1e-8;
struct LP{
 int m=0,F[N],G[H];Row a[H+1],orig[H];
 LP(){iota(F,F+N,0);a[0].fill(-1);a[0][N]=0; for(int j=0;j<N;j++)a[0][j]-=1e-6*((j*193)%79);}
 void pivot(int r,int s){
  double d=1/a[r][s];a[r][s]=1;
  for(double &z:a[r])z*=d;
  for(int i=0;i<=m;i++)if(i!=r){
   double t=a[i][s];a[i][s]=0;
   if(t!=0)for(int j=0;j<=N;j++)a[i][j]-=t*a[r][j];
  }
  swap(F[s],G[r]);
 }
 void add(Row w){
  orig[m]=w; int r=++m;G[r]=N+r-1;
  a[r].fill(0);a[r][N]=w[N]+1e-7*((r*7919)%113);
  for(int j=0;j<N;j++)if(F[j]<N)a[r][j]=w[F[j]];
  for(int i=1;i<r;i++)if(G[i]<N){
   double t=w[G[i]];
   for(int j=0;j<=N;j++)a[r][j]-=t*a[i][j];
  }
 }
 void start(){
  for(int t=0;t<10000;t++){
   int s=-1,r=-1;
   for(int j=0;j<N;j++)if(a[0][j]<-eps&&(s<0||a[0][j]<a[0][s]))s=j;
   if(s<0)return;
   for(int i=1;i<=m;i++)if(a[i][s]>eps&&(r<0||a[i][N]/a[i][s]<a[r][N]/a[r][s]-1e-11))r=i;
   assert(r>0);pivot(r,s);
  }cerr<<"cycle "<<nodes<<endl;abort();
 }
 void solve(){
  for(int t=0;t<10000;t++){
   int s=-1,r=-1;
   for(int i=1;i<=m;i++)if(a[i][N]<-eps&&(r<0||a[i][N]<a[r][N]))r=i;
   if(r<0)return;
   for(int j=0;j<N;j++)if(a[r][j]<-eps&&(s<0||a[0][j]/a[r][j]>a[0][s]/a[r][s]+1e-11))s=j;
   if(s<0){cerr<<nodes<<" "<<m<<" "<<a[r][N]<<" "<<a[0][N]<<endl;abort();}pivot(r,s);
  }cerr<<"cycle "<<nodes<<endl;abort();
 }
 bool cert(){
  long long z[N+1]={},dlist[H]={};
  for(int j=0;j<N;j++)if(F[j]>=N){
   auto &w=orig[F[j]-N];long long d=max(0LL,llround(1e9*a[0][j]));
   dlist[F[j]-N]=d;assert(d<1000000000000LL);
   for(int k=0;k<=N;k++)z[k]+=d*int(w[k]);
  }
  if(100*(*min_element(z,z+N))<51*z[N])return false;
  cout<<"L";
  for(int i=0;i<m;i++)if(dlist[i])cout<<" "<<i<<" "<<dlist[i];
  cout<<" -1\n";return true;
 }
 void go(){
  ++nodes;solve();
  if(a[0][N]<1.9611&&cert()){leaves++;return;}
  double x[N]={};for(int i=1;i<=m;i++)if(G[i]<N)x[G[i]]=a[i][N];
  int t=-1;double best=1+eps;
  for(int l=0;l<N;l++){
   double y=1e6;
   for(auto &w:b[l]){double z=0;for(int j=0;j<N;j++)z+=x[j]*w[j];y=min(y,z);}
   if(y>best)t=l,best=y;
  }
  if(nodes<25)cerr<<m<<" "<<a[0][N]<<" "<<accumulate(x,x+N,0.)<<" "<<best<<" "<<t<<endl;assert(m<125);
  if(t<0){cerr<<"candidate "<<a[0][N]<<endl;for(int j=0;j<N;j++)if(x[j]>eps)cerr<<u[j]<<v[j]<<" "<<x[j]<<endl;exit(1);}
  cout<<"B "<<t<<"\n";for(int k=0;k<5;k++){
   LP q=*this;q.add(b[t][k]);q.go();
   if(m<=65)cerr<<m<<" "<<t<<" "<<k<<" "<<nodes<<endl;
  }
 }
};
int main(){
 int e=0,l=0;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j)u[e]=i,v[e++]=j;
 for(int i=0;i<7;i++)for(int j=0;j<N;j++)base[i][j]=(u[j]==i+1)-(u[j]==i);
 for(int s=0;s<256;s++)if(__builtin_popcount(s)==3){
  int h=0;
  for(int k=0;k<8;k++)if(!(s>>k&1)){
   for(int j=0;j<N;j++){
    bool hit=(s>>u[j]&1)||(s>>v[j]&1);
    b[l][h][j]=hit&&u[j]!=k;
    if(!h)base[7+l][j]=int(hit)-(u[j]==k);
   }
   b[l][h++][N]=1;
  }
  base[7+l][N]=1;l++;
 }
 LP p;for(auto w:base)p.add(w);p.start();p.go();cerr<<nodes<<" "<<leaves<<endl;
}
