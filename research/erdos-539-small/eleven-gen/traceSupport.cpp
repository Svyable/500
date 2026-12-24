#include <bits/stdc++.h>
using namespace std; const int N=11,Q=8;
using Row=array<int,N>; 
struct Pat{vector<int>s;int b;};
vector<Pat>pat; 
struct State{Row R;vector<int>b; bool operator<(State const&o)const{return tie(R,b)<tie(o.R,o.b);} };
using Set=set<State>;
int key(int d,int a,int b){int k=0,m=1;while(d--){k+=m*max(0,a%7-b%7);m*=7;a/=7;b/=7;}return k;}
bool budget(vector<int>&K,vector<int>&bs){int m=1;for(int b:bs){int cnt=0;for(int x:K)cnt+=((x/m)%7==0);if(cnt>b||((int)K.size()-cnt)>8-b)return false;m*=7;}return true;}
Set children(State const&s){
 int target=-1;for(int i=1;i<N;i++)if(s.R[i]==s.R[i-1]){target=s.R[i];break;}
 if(target==-1)return {};
 Set result;
 for(auto&h:pat){
  if(h.s.front()<3 || h.s.back()<3)continue;
  Row R;auto rem=h.s;vector<int>bs=s.b;bs.insert(bs.begin(),h.b);
  function<void(int,vector<int> const&)> rec=[&](int p,vector<int> const&K){
   if(p==N){
    int mn=1e9,mx=-1;for(int x:R)if(x/7==target){mn=min(mn,x);mx=max(mx,x);}
    if(mn<mx&&budget(const_cast<vector<int>&>(K),bs)){
      for(int z:K){
        int SC=0,TC=0;
        for(int a=0;a<N;a++){
          bool source=false,sink=false;
          for(int b=0;b<N;b++){source|=key(bs.size(),R[a],R[b])==z;sink|=key(bs.size(),R[b],R[a])==z;}
          SC+=source;TC+=sink;
        }
        if(SC<3||TC<3)return;
      }
      result.insert({R,bs});}

    return;
   }
   for(int v=0;v<(int)rem.size();v++)if(rem[v]>0){
    R[p]=7*s.R[p]+v;
    if(p&&R[p]<R[p-1])continue;
    vector<int>K2=K;
    auto add=[&](int x){if(find(K2.begin(),K2.end(),x)==K2.end())K2.push_back(x);};
    add(0);
    for(int j=0;j<p;j++){add(key(bs.size(),R[p],R[j]));add(key(bs.size(),R[j],R[p]));if(K2.size()>8)break;}
    if(K2.size()>8)continue;
    if(!budget(K2,bs))continue;
    int maxcount=1, cc=1;for(int h=1;h<=p;h++){if(R[h]==R[h-1])cc++;else cc=1;maxcount=max(maxcount,cc);}
    int lower=maxcount>=9?8:maxcount==8?7:maxcount==7?6:maxcount==6?5:maxcount;
    if((int)K2.size()+lower>9)continue;
    rem[v]--;rec(p+1,K2);rem[v]++;
   }
  };
  rec(0,{});
 }
 return result;
}
string lit(State const&s){
 string a="([";for(int i=0;i<N;i++){if(i)a+=",";a+=to_string(s.R[i]);}
 a+="],[";for(int i=0;i<(int)s.b.size();i++){if(i)a+=",";a+=to_string(s.b[i]);}return a+"])";
}
int main(){int pn;cin>>pn;for(int k=0;k<pn;k++){int r;cin>>r;vector<int>s(r);for(int&x:s)cin>>x;int t;for(int i=0;i<r*r;i++)cin>>t;cin>>t;while(t--){int b;cin>>b;pat.push_back({s,b});}}
 Set cur={{Row{}, {}}};
 ofstream out("tree.txt");for(int d=0;d<6;d++){
  cout<<d<<" "<<cur.size()<<"\n";Set next;
  for(auto&s:cur){auto ch=children(s);out<<d<<" "<<lit(s)<<" "<<ch.size();for(auto&a:ch){out<<" "<<lit(a);next.insert(a);}out<<"\n";}
  cur=move(next);
 }
}
