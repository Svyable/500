#include <bits/stdc++.h>
using namespace std;
using Z=__uint128_t;
ostream& operator<<(ostream &o,Z v){ if(v>=10)o<<v/10;return o<<int(v%10); }
using Key=array<int,9>;
using Poly=vector<pair<int,Z>>;
map<Key,Poly> memo;
const int R=24;
int sumI=0;
// A sorted key carries (remaining X, remaining Y, remaining Z) for each symbol.
// The three base-24 digits index the nonconstant equality states.
const Poly& calc(Key key){
 auto [it,nu]=memo.try_emplace(key);auto &res=it->second;if(!nu)return res;
 int ix=-1,best=99999,nb=0,nc=0,nbc=0;
 for(int x:key){nb+=x/10%10!=0;nc+=x%10!=0;nbc+=(x%10!=0 && x/10%10!=0);}
 for(int i=0;i<9;i++)if(key[i]>=100){
    int b=key[i]/10%10>0,c=key[i]%10>0;
    int cost=(nbc+b*nc+c*nb-2*b*c)*10-key[i]/100;
    if(cost<best)ix=i,best=cost;
 }
 if(ix<0){res.push_back({0,1});return res;}
 map<int,Z> p;
 for(int j=0;j<9;j++)if(key[j]/10%10)
 for(int k=0;k<9;k++)if(key[k]%10 && (ix==j || ix==k || j==k)){
    int shift=ix==j?(ix==k?0:1):ix==k?R:R*R;
    Key t=key;t[ix]-=100;t[j]-=10;t[k]--;sort(t.begin(),t.end());
    for(auto &[m,v]:calc(t)) p[m+shift]+=v;
 }
 res.assign(p.begin(),p.end());sumI+=res.size();return res;
}
int main(){
 string a="431111111";sort(a.begin(),a.end());int n=0;Z fact=1;
 for(char x:a){int f=x-'0';for(int i=1;i<=f;i++)fact=fact*(++n)/i;}
 if(n!=14 || a.size()!=9)return 1;
 vector<string> variants;string b=a;do{variants.push_back(b);}while(next_permutation(b.begin(),b.end()));
 Z N=fact*variants.size();map<Key,int> mult;
 for(auto &y:variants)for(auto &z:variants){Key t;for(int i=0;i<9;i++)t[i]=(a[i]-48)*100+(y[i]-48)*10+z[i]-48;sort(t.begin(),t.end());mult[t]++;}
 map<int,Z> out;
 for(auto &[t,m]:mult){for(auto &[k,v]:calc(t))out[k]+=m*v;}
 Z total=0,h=0;cout<<n<<" "<<N<<endl;for(auto [k,v]:out){
 int i=k%R,j=k/R%R,l=k/R/R;
 cout<<n-i-j-l<<" "<<i<<" "<<j<<" "<<l<<" "<<v<<"\n";
 total+=v;if(!j&&!l)h+=v;
 }
 cerr<<a<<" N="<<N<<" H="<<h<<" total="<<total<<" bad="<<(double)total/(double)N/(double)N<<" orbits="<<mult.size()<<" states="<<memo.size()<<" terms="<<sumI<<" time="<<(double)clock()/CLOCKS_PER_SEC<<endl;
}
