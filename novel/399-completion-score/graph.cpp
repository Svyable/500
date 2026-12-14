#include <bits/stdc++.h>
using namespace std;
using LL=long long;
using U=__uint128_t;
using Poly=array<LL,15>;
using Table=array<Poly,15>;
// L counts equal columns left. M is the histogram of the third word so far.
int L[9],x[14],y[14],M[9],d;
Table T;
struct Hash{size_t operator()(U a)const{return uint64_t(a)^(uint64_t(a>>64)*100003);}};unordered_map<U,Poly,Hash> memo;
// Four bits per histogram bin. The 25 bins use 100 bits.
U wt(int l,int v){return U(1)<<(4*(v+5*l));}
const Poly& rest(U key,int rem){
 auto [it,f]=memo.try_emplace(key);
 auto &r=it->second;if(!f)return r;
 if(!rem){int a=0,b=0,c=0;for(int v:M){a+=v==1;b+=v==3;c+=v==4;}r[0]=(a==7&&b==1&&c==1);return r;}
 int i=0;while(!L[i])i++;
 U s=key-wt(L[i],M[i]);--L[i];s+=wt(L[i],M[i]);
 for(int j=0;j<9;j++)if(M[j]<4){
    U t=s-wt(L[j],M[j]);++M[j];t+=wt(L[j],M[j]);
    auto &p=rest(t,rem-1);
    for(int l=0;l<rem;l++)r[l+(i==j)]+=p[l];
    --M[j];
 }
 ++L[i];return r;
}
// On each mismatching column choose one of the two labels.
void rec(int pos,int count,int doubles,int threes,int fours,U key){
 if(pos==d){
    auto &r=rest(key,14-d);
    for(int i=0;i<=14-d;i++)T[count][i]+=r[i];
    return;
 }
 for(int side=0;side<2;side++){
    int v=side?x[pos]:y[pos],val=M[v]+1;
    int dd=doubles+(val==2),tt=threes+(val==3),ff=fours+(val==4);
    if(dd>2||ff>1||val>4)continue;
    M[v]++;
    rec(pos+1,count+side,dd,tt,ff,key-wt(L[v],val-1)+wt(L[v],val));
    M[v]--;
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int m=0,norb=0;string g;
 while(cin>>m>>g){
    if(g.size()!=28 || g.find_first_not_of("012345678")!=string::npos || m<=0)return 1;
    fill(L,L+9,0);d=0;T={};
    for(int i=0;i<28;i+=2){
        int u=g[i]-'0',v=g[i+1]-'0';
        if(u!=v){x[d]=u;y[d++]=v;}else L[u]++;
    }
    if(*max_element(L,L+9)>4)return 1;
    U key=0;for(int l:L)key+=wt(l,0);
    rec(0,0,0,0,0,key);
    cout<<m<<" "<<d;
    for(int i=0;i<=d;i++)for(int j=0;j<=14-d;j++)cout<<" "<<T[i][j];
    cout<<"\n";++norb;
    if(norb%50000==0)cerr<<norb<<" "<<memo.size()<<" "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 }
}
