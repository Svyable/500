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

map<Mask,int> deletions;
set<int> outsiders;
void cover(const vector<Mask> &conflict,int id,Mask lost,int left){
  for(Mask pair:conflict) if(!(lost&pair)) {
    if(!left)return;
    // An uncovered edge forces deletion of at least one endpoint.
    Mask first=pair&(-pair);
    cover(conflict,id,lost|first,left-1);
    cover(conflict,id,lost|(pair^first),left-1);
    return;
  }
  need(left==0); // No set of fewer than three deletions succeeds.
  auto result=deletions.emplace(lost,id);
  need(result.second || result.first->second==id);
  outsiders.insert(id);
}

int main(){
  vector<Word> K;
  for(auto row:{"00000000000","02200211000","02120001010","00220212221"})
    for(int x=0;x<3;++x)for(int y=0;y<3;++y){
      Word w=plane(x,y);
      for(int j=0;j<11;++j)w[j]=(w[j]+row[j]-'0')%3;
      K.push_back(w);
    }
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
    cover(conflict,id,0,3);
  }
  need(tested==177111 && outsiders.size()==72 && deletions.size()==72);
  printf("%d outsiders, %zu feasible words, %zu distinct deletion sets\n",
         tested,outsiders.size(),deletions.size());

  // Explicit 34-word lower bound. Slots 0, 9 and 30 are zero-based.
  vector<Word> code;
  for(int i=0;i<36;++i)if(i!=0 && i!=9 && i!=30)code.push_back(K[i]);
  code.push_back({0,0,0,0,0,2,1,0,0,0,0});
  need(set<Word>(code.begin(),code.end()).size()==34);
  map<Word,int> groups;
  for(Word w:code){
    Word origin=plane(w[0],w[4]);
    for(int i=0;i<11;++i)w[i]=(w[i]+3-origin[i])%3;
    ++groups[w];
  }
  vector<int> counts;
  for(auto &entry:groups)counts.push_back(entry.second);
  sort(counts.begin(),counts.end());
  need(counts==vector<int>({1,8,8,8,9}));
  int triples=0;
  for(int i=0;i<34;++i)for(int j=0;j<i;++j)for(int h=0;h<j;++h){
    need(separated(code[i],code[j],code[h]));
    ++triples;
  }
  need(triples==5984);
  printf("34-word witness, 5 occupied planes, %d separated triples\n",triples);
}
