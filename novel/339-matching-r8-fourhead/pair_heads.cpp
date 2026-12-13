#include <bits/stdc++.h>
using namespace std;
int main(){
 static int id[25][25][25][25];memset(id,-1,sizeof id);int j=0;
 for(int a=0;a<21;a++)for(int b=a+1;b<21;b++)for(int c=b+1;c<21;c++)for(int d=c+1;d<21;d++)id[a][b][c][d]=j++;
 set<pair<int,int>> rows;
 for(int a=0;a<18;a++)for(int b=a+1;b<19;b++)for(int c=b+1;c<20;c++)for(int d=c+1;d<21;d++)for(int e=d+1;e<22;e++)for(int f=e+1;f<23;f++)for(int g=f+1;g<24;g++)for(int h=g+1;h<25;h++){
 int C[]={a,b,c,d,e,f,g,h},B[8],comp[17],idx=0,t=0;bool bad=true;
 for(int i=0;i<8;i++)bad &= C[i]>=3*i+2; if(bad)continue;
 for(int x=0;x<25;x++){if(t<8&&C[t]==x)t++;else comp[idx++]=x;}
 bad=true;for(int i=0;i<8;i++){B[i]=comp[2*i+1];bad &= B[i]>=3*i+2;}if(bad)continue;
 int x=id[a][b][c][d],y=id[B[0]][B[1]][B[2]][B[3]];if(x>y)swap(x,y);rows.insert({x,y});
 }
 cerr<<"patterns "<<j<<" pair rows "<<rows.size()<<endl;
 for(auto [x,y]:rows)cout<<x<<" "<<y<<"\n";
}
