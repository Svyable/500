#include<bits/stdc++.h>
// g++ -O3 -std=c++17 search.cpp && ./a.out
// Enumerate unordered rooted trees by removing the greatest child ID.
// a[i][d] sums vertex weight products over d cuts and component colours,
// with root colour fixed at i. Arithmetic wraps modulo 2^64.
// Matching rooted decks force matching keys. Check positive hits separately.
using namespace std;
using U=uint64_t;
struct T{U a[4][5]={}; int c,p,n;};
vector<T> t(1); int st[24]; mt19937_64 rng(791);U w[4];
string show(int i){string s="["; for(;t[i].c;i=t[i].p)s+=show(t[i].c);return s+"]";}
int main(){
  for(auto& x:w)x=rng();
  T l{};l.n=1;for(int i=0;i<4;i++)l.a[i][0]=w[i]; t.push_back(l);st[1]=1;
  for(int n=2;n<=18;n++){
    st[n]=t.size();unordered_map<U,int> seen; int hits=0;
    for(int j=1;j<st[n];j++){
      auto a=t[j];int k=n-a.n;
      for(int h=st[k];h<st[k+1];h++){
        // h encodes the root with all remaining children.
        auto b=t[h];if(b.c>j)continue;
        T z{};z.c=j;z.p=h;z.n=n;U sum[5]={};
        // Cutting the edge sums all child colours at one lower grade.
        for(auto &r:a.a)for(int d=1;d<=4;d++)sum[d]+=r[d-1];
        for(int i=0;i<4;i++)for(int d=0;d<=4;d++)for(int e=0;e+d<=4;e++)z.a[i][d+e]+=(a.a[i][d]+sum[d])*b.a[i][e];
        int D=n<=5?1:n<=10?2:n<=17?3:4; U key=0;for(int d=1;d<=D;d++)key=key*413+z.a[0][d];
        int &p=seen[key];if(p&&hits++<3)cerr<<show(p)<<" ["<<show(j)<<show(h).substr(1)<<endl;
        p=t.size();t.push_back(z);
    }}
    cerr<<n<<" "<<t.size()-st[n]<<" hits "<<hits<<endl;
}}
