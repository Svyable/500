// Diagonal-mark coefficient enumerator and restriction-family search.
// Positive controls: m=0 gives Onn l(6)=199065600; m=3 gives 829440/165888.
// See README.md for the table and its exact scope.
#include <bits/stdc++.h>
using namespace std;
vector<array<int,6>> P;
int par(array<int,6>p){int s=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)s+=p[i]>p[j];return s&1;}
vector<int> cyc(array<int,6>p){vector<int>v;int seen[6]={};for(int i=0;i<6;i++)if(!seen[i]){int j=i,c=0;while(!seen[j]){seen[j]=1;j=p[j];c++;}v.push_back(c);}sort(v.rbegin(),v.rend());return v;}
array<int,6> compose(array<int,6>a,array<int,6>b){array<int,6>c;for(int i=0;i<6;i++)c[i]=a[b[i]];return c;}
vector<array<int,6>> subgroup(vector<array<int,6>> gens){
 set<array<int,6>> s; array<int,6> id={0,1,2,3,4,5}; s.insert(id);
 bool ch=true; while(ch){ch=false; vector<array<int,6>> cur(s.begin(),s.end());
  for(auto a:cur)for(auto g:gens){auto c=compose(g,a); if(!s.count(c)){s.insert(c);ch=true;}}}
 return vector<array<int,6>>(s.begin(),s.end());
}
long long coeff(bool allow[6][720],int m,vector<int>v){
 unordered_map<unsigned long long,long long> cur,nxt;cur.reserve(65536);cur[0]=1;
 for(int i=0;i<6;i++){
  struct Cand{unsigned long long bits,C;int delta;};vector<Cand>cand;
  for(int k=0;k<720;k++){auto p=P[k]; if(i<m&&p[i]!=i)continue; if(!allow[i][k])continue;
   unsigned long long bits=0,C=0;int delta=par(p);
   for(int j=0;j<6;j++){int q=(i==j&&i<m)?v[j]:p[j];bits|=1ULL<<(6*j+q);for(int aa=q+1;aa<6;aa++)C|=1ULL<<(6*j+aa);}
   cand.push_back({bits,C,delta});}
  nxt.clear();nxt.reserve(cur.size()*2);
  for(auto [mask,val]:cur)for(auto c:cand){if(mask&c.bits)continue;int d=c.delta^__builtin_parityll(mask&c.C);nxt[mask|c.bits]+=d?-val:val;}
  cur.swap(nxt);
 }
 return cur[(1ULL<<36)-1];
}
int main(){
 array<int,6>a={0,1,2,3,4,5};do P.push_back(a);while(next_permutation(a.begin(),a.end()));
 struct Fam{string name; bool allow[6][720];};
 vector<Fam> fams;
 auto add=[&](string name,function<bool(int,array<int,6>)> f){Fam F;F.name=name;for(int i=0;i<6;i++)for(int k=0;k<720;k++)F.allow[i][k]=f(i,P[k]);fams.push_back(F);};
 add("all",[](int i,auto p){return true;});
 add("even",[](int i,auto p){return par(p)==0;});
 add("odd",[](int i,auto p){return par(p)==1;});
 for(int pat=0;pat<8;pat++) add("signpat"+to_string(pat),[pat](int i,auto p){return par(p)==((pat>>(i%3))&1);});
 vector<vector<int>> types={{6},{5,1},{4,2},{4,1,1},{3,3},{3,2,1},{3,1,1,1},{2,2,2},{2,2,1,1}};
 for(auto t:types){string nm="cyc";for(int x:t)nm+=to_string(x);
   add(nm,[t](int i,auto p){return cyc(p)==t;});
   add(nm+"-first3",[t](int i,auto p){return i>=3||cyc(p)==t;});
   add(nm+"-last3",[t](int i,auto p){return i<3||cyc(p)==t;});
 }
 for(int c=0;c<6;c++) add("fixnext"+to_string(c),[c](int i,auto p){return p[(i+1)%6]==(i+c)%6;});
 for(int c=0;c<6;c++) add("fixprev"+to_string(c),[c](int i,auto p){return p[(i+5)%6]==(i+c)%6;});
 add("pos0diag",[](int i,auto p){return p[i]==0;});
 vector<pair<string,vector<array<int,6>>>> subs;
 subs.push_back({"A6",subgroup({{1,2,0,3,4,5},{1,0,3,2,4,5}})});
 subs.push_back({"S5stab5",subgroup({{1,0,2,3,4,5},{1,2,3,4,0,5}})});
 subs.push_back({"S3xS3",subgroup({{1,0,2,3,4,5},{1,2,0,3,4,5},{0,1,2,4,3,5},{0,1,2,4,5,3}})});
 subs.push_back({"wreathPairs",subgroup({{1,0,2,3,4,5},{0,1,3,2,4,5},{0,1,2,3,5,4},{2,3,0,1,4,5},{2,3,4,5,0,1}})});
 subs.push_back({"D12",subgroup({{1,2,3,4,5,0},{0,5,4,3,2,1}})});
 subs.push_back({"C6",subgroup({{1,2,3,4,5,0}})});
 subs.push_back({"Frob20mod5",subgroup({{1,2,3,4,0,5},{0,2,4,1,3,5}})});
 subs.push_back({"affine6",subgroup({{1,2,3,4,5,0},{5,4,3,2,1,0}})});
 subs.push_back({"Sylow3x",subgroup({{1,2,0,4,5,3},{3,4,5,0,1,2}})});
 subs.push_back({"Sylow2x",subgroup({{1,0,3,2,4,5},{2,3,0,1,4,5},{0,1,2,3,5,4},{4,5,2,3,0,1}})});
 {
   vector<array<int,6>> gens; vector<pair<int,int>> pairs={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
   for(auto g0: vector<array<int,4>>{{{1,0,2,3}},{{1,2,3,0}}}){array<int,6> g;for(int i=0;i<6;i++){int x=g0[pairs[i].first],y=g0[pairs[i].second];if(x>y)swap(x,y);g[i]=find(pairs.begin(),pairs.end(),make_pair(x,y))-pairs.begin();}gens.push_back(g);}
   subs.push_back({"S4pairs",subgroup(gens)});
 }
 for(auto [nm,sub]:subs){
   cerr<<nm<<" order "<<sub.size()<<"\n"; set<array<int,6>> S(sub.begin(),sub.end());
   add(nm,[S](int i,auto p){return S.count(p);});
   array<int,6> t={1,0,2,3,4,5}, c={1,2,3,4,5,0};
   add(nm+"-cosetT",[S,t](int i,auto p){return S.count(compose(t,p));});
   add(nm+"-cosetCalt",[S,c](int i,auto p){return i%2? S.count(compose(c,p)) : S.count(p);});
   add(nm+"-rowshift",[S](int i,auto p){array<int,6> sh,shi;for(int j=0;j<6;j++){sh[j]=(j+i)%6;shi[j]=(j-i+6)%6;}return S.count(compose(shi,compose(p,sh)));});
   add(nm+"-first3",[S](int i,auto p){return i>=3||S.count(p);});
   add(nm+"-last3",[S](int i,auto p){return i<3||S.count(p);});
 }
 for(auto &F:fams)for(int m=3;m<=6;m++){
   vector<int>id(m);iota(id.begin(),id.end(),0);
   vector<vector<int>>reps={id}; auto s=id;swap(s[0],s[1]);reps.push_back(s);
   s=id;rotate(s.begin(),s.begin()+1,s.begin()+3);reps.push_back(s);
   if(m>=4){s=id;swap(s[0],s[1]);swap(s[2],s[3]);reps.push_back(s);s=id;rotate(s.begin(),s.begin()+1,s.begin()+4);reps.push_back(s);}
   if(m>=5){s=id;rotate(s.begin(),s.begin()+1,s.end());reps.push_back(s);}
   if(m>=6){reps.push_back({1,2,0,4,5,3});reps.push_back({1,0,3,2,5,4});}
   vector<long long>vals;for(auto r:reps)vals.push_back(coeff(F.allow,m,r));
   bool all2=all_of(vals.begin(),vals.end(),[](long long x){return x%2==0;});
   bool all3=all_of(vals.begin(),vals.end(),[](long long x){return x%3==0;});
   cout<<F.name<<" m="<<m<<(all2?" ALL2":" ODD")<<(all3?" ALL3":" NOT3")<<":";
   for(auto x:vals)cout<<" "<<x;cout<<"\n"<<flush;
 }
}
