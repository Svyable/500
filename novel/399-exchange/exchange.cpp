// Deletion cost for inserting outside words in the four-plane normal form.
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Word = array<int,11>;
using Mask = unsigned long long;

void need(bool ok) {
  if(!ok)throw runtime_error("stability check failed");
}
Word plane(int x,int y){
  return {x,x,x,x,y,y,y,(x+y)%3,(x+y)%3,(x+3-y)%3,(x+3-y)%3};
}
bool separated(const Word &v,const Word &w,const Word &u){
  for(int j=0;j<11;++j)
    if(v[j]!=w[j] && v[j]!=u[j] && w[j]!=u[j])return true;
  return false;
}


constexpr int limit=10, halfN=1<<18;
struct Rule { Mask lost, kept; int id; };
vector<Rule> rules;
vector<Word> K;
Word words[177147];
Mask sep[11][3][3];
unsigned bits[177147][3];
// Partition covers by the first deleted endpoint of the next uncovered edge.
void split(const vector<Mask>& edges,int id,Mask lost,Mask kept,int left){
  for(Mask edge:edges) if(!(lost&edge)){
    if(!left)return;
    Mask choices=edge&~kept;
    while(choices){
      Mask bit=choices&-choices;
      split(edges,id,lost|bit,kept,left-1);
      kept|=bit;
      choices-=bit;
    }
    return;
  }
  rules.push_back({lost,kept,id});
}

// Visit each extension by at most left optional bits once.
template<class F>
void expand(int mask,int freeBits,int left,const F& visit){
  visit(mask);
  while(left && freeBits){
    int bit=freeBits&-freeBits;
    freeBits-=bit;
    expand(mask|bit,freeBits,left-1,visit);
  }
}

int best[limit+1];
long long checked[limit+1];
vector<int> chosen;
// Every candidate already separates from every pair of retained or chosen words.
// Choosing i only creates new tests involving i and one previous word.
void search(Mask lost,int d,const vector<int>& pool){
  if(int(chosen.size())>best[d]){
    best[d]=chosen.size();
    printf("d=%d max=%d mask=%llx additions",d,best[d],lost);
    for(int id:chosen)printf(" %d",id);
    puts("");fflush(stdout);
  }
  for(int i=int(pool.size())-1;i>=0 && int(chosen.size())+i+1>best[d];--i){
    Word u=words[pool[i]];
    vector<int> next;
    for(int j=0;j<i;++j){
      Word v=words[pool[j]];
      Mask covered=lost;
      for(int k=0;k<11;++k)covered|=sep[k][u[k]][v[k]];
      if(covered!=(1ULL<<36)-1)continue;
      unsigned distinct=2047;
      for(int k=0;k<3;++k)distinct&=~(bits[pool[i]][k]&bits[pool[j]][k]);
      bool ok=true;
      for(int k:chosen){
        unsigned good=distinct;
        for(int t=0;t<3;++t)good&=~(bits[k][t]&(bits[pool[i]][t]|bits[pool[j]][t]));
        if(!good)ok=false;
      }
      if(ok)next.push_back(pool[j]);
    }
    chosen.push_back(pool[i]);
    search(lost,d,next);
    chosen.pop_back();
  }
}

vector<int> bucket[halfN], pool[halfN];
int main(){

  for(auto row:{"00000000000","02200211000","02120001010","00220212221"})
    for(int x=0;x<3;++x)for(int y=0;y<3;++y){
      Word w=plane(x,y);
      for(int j=0;j<11;++j)w[j]=(w[j]+row[j]-'0')%3;
      K.push_back(w);
    }
  for(int k=0;k<11;++k)for(int a=0;a<3;++a)for(int b=0;b<3;++b)
    for(int i=0;i<36;++i)if(a!=b && K[i][k]!=a && K[i][k]!=b)
      sep[k][a][b]|=1ULL<<i;
  int tested=0;
  vector<Mask> conflict;
  for(int id=0;id<177147;++id){
    int v=id;
    Word u;
    for(int &digit:u){digit=v%3;v/=3;}
    if(find(K.begin(),K.end(),u)!=K.end())continue;
    ++tested;
    conflict.clear();
    for(int i=0;i<36;++i)for(int j=0;j<i;++j)
      if(!separated(K[i],K[j],u)) conflict.push_back((1ULL<<i)|(1ULL<<j));
    words[id]=u;
    for(int k=0;k<11;++k)bits[id][u[k]]|=1u<<k;
    split(conflict,id,0,0,limit);
  }

  need(tested==177111);
  // Index rules by low half, then reuse the high-half pools for each bucket.
  for(int i=0;i<int(rules.size());++i){
    auto r=rules[i];
    expand(r.lost&(halfN-1),~(r.lost|r.kept)&(halfN-1),
           limit-__builtin_popcountll(r.lost),[i](int m){bucket[m].push_back(i);});
  }
  vector<int> touched;
  for(int m=0;m<halfN;++m){
    if(m%8192==0)fprintf(stderr,"%d\n",m);
    int used=__builtin_popcount(m);
    for(int i:bucket[m]){
      auto r=rules[i];
      int hi=r.lost>>18;
      expand(hi,(halfN-1)&~(hi|(r.kept>>18)),limit-used-__builtin_popcount(hi),
        [&](int n){
          if(pool[n].empty())touched.push_back(n);
          pool[n].push_back(r.id);
        });
    }
    for(int n:touched){
      int d=used+__builtin_popcount(n);
      ++checked[d];
      if(int(pool[n].size())>best[d])search(m|(Mask(n)<<18),d,pool[n]);
      pool[n].clear();
    }
    touched.clear();
  }
  for(int d=0;d<=limit;++d)printf("%d %lld %d\n",d,checked[d],best[d]);
}
