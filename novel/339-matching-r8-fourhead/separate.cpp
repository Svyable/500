#include <bits/stdc++.h>
using namespace std;
struct P{int id,mask,last;double v;};
int main(){
 vector<P> p;int i=0;
 for(int a=0;a<21;a++)for(int b=a+1;b<21;b++)for(int c=b+1;c<21;c++)for(int d=c+1;d<21;d++){
 double v;if(!(cin>>v))return 2;if(v>1e-7)p.push_back({i,(1<<a)|(1<<b)|(1<<c)|(1<<d),d,v});i++;}
 sort(p.begin(),p.end(),[](P a,P b){return a.v>b.v;});int n=p.size();long long count=0;const double threshold=2+1e-7;
 for(int a=0;a<n;a++){if(3*p[a].v<=threshold)break;
 for(int b=a+1;b<n;b++){if(p[a].v+2*p[b].v<=threshold)break;if(p[a].mask&p[b].mask)continue;
 int m=p[a].mask|p[b].mask;
 for(int c=b+1;c<n;c++){if(p[a].v+p[b].v+p[c].v<=threshold)break;if(m&p[c].mask)continue;
 int U=m|p[c].mask,ds[]={p[a].last,p[b].last,p[c].last};sort(ds,ds+3);bool good=true;
 for(int k=0;k<3;k++)if(24-ds[k]-__builtin_popcount((unsigned)U>>(ds[k]+1))<4*(3-k)){good=false;break;}
 if(!good)continue;cout<<p[a].id<<" "<<p[b].id<<" "<<p[c].id<<"\n";
 if(++count>=30000){cerr<<"capped "<<count<<"\n";return 0;}
 }}}cerr<<"complete "<<count<<"\n";
}
