#include<bits/stdc++.h>
using namespace std;
int a[100][30],m[100][3],n,d,k,p,best=100000;
mt19937 g;
void update(int i,int j,int v){
 for(int r=0;r<p;r++){
 int l=i*p+r,t=(v+(r%3)*((j==9?0:j%4)!=3)+(r/3)*((j==9?0:j%4)==3?1:(j==9?0:j%4)))%3;
 m[l][a[l][j]]&=~(1<<j);m[l][t]|=1<<j;a[l][j]=t;
 }}
int cost(int i){
 int s=0;auto x=m[i*p];
 for(int j=0;j<d;j++)if(j!=i*p){
 auto y=m[j];int u=x[1]&y[2]|x[2]&y[1],v=x[0]&y[2]|x[2]&y[0],w=x[1]&y[0]|x[0]&y[1];
 for(int l=j+1;l<d;l++)if(l!=i*p&&!(u&m[l][0]|v&m[l][1]|w&m[l][2]))s+=6/(1+(j/p==i)+(l/p==i));
 }return s;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);p=atoi(argv[2]);k=atoi(argv[3]);d=p*k;g.seed(atoi(argv[4]));
 for(;;){
 for(int i=0;i<k;i++)for(int j=0;j<n;j++)update(i,j,g()%3);
 for(int z=0;z<50000;z++){
 int i=1+g()%(k-1),j=g()%n,b=a[i*p][j],c=cost(i);
 update(i,j,(b+1+g()%2)%3);int e=cost(i);
 if(e>c&&g()/4294967296.>exp((c-e)/(6*(1.1-1.07*(z%5000)/5000.))))update(i,j,b);
 if(z%100==0||!e){
 int f=0;for(int h=0;h<k;h++)f+=cost(h);
 if(f<best){best=f;cerr<<z<<" "<<f<<endl;if(!f){for(int h=0;h<d;h++){for(int t=0;t<n;t++)cout<<a[h][t];cout<<endl;}return 0;}}
 }
 }
 }}
