#include <bits/stdc++.h>
using namespace std;using U=uint64_t;constexpr int N=180558,W=(N+63)/64;
array<array<U,W>,512> chains{};
array<U,W> remaining{};
vector<array<int,9>> perms;
int main(){
 ifstream in;string line;
 array<int,9> a{}; iota(a.begin(),a.end(),0);
 auto longChain = [](const array<int,9>& q) {
   int up[9]{},down[9]{};
   for(int i=0;i<9;++i){up[i]=down[i]=1;for(int j=0;j<i;++j) {
     if(q[j]<q[i])up[i]=max(up[i],up[j]+1);
     else down[i]=max(down[i],down[j]+1);
   }if(up[i]>=4||down[i]>=4)return true;}
   return false;
 };
 do {if(a[0]<a[8] && longChain(a))perms.push_back(a);}while(next_permutation(a.begin(),a.end()));
 if(perms.size()!=N)return 1;
 vector<int> ids(N,-1);
 for(int i=0;i<N;i++){
  int pos[9];for(int j=0;j<9;j++)pos[perms[i][j]]=j;
  bool inc[512]={true},dec[512]={true};remaining[i/64]|=U(1)<<(i%64);
  for(int m=1;m<512;m++){int h=31-__builtin_clz(m),t=m^(1<<h);
   inc[m]=inc[t]&&(!t||pos[31-__builtin_clz(t)]<pos[h]);
   dec[m]=dec[t]&&(!t||pos[31-__builtin_clz(t)]>pos[h]);
   if(inc[m]||dec[m])chains[m][i/64]|=U(1)<<(i%64);
  }
 }
 in=ifstream("rank-templates-multi.txt");int id=0,ct=0;
 while(getline(in,line)){stringstream s(line);int bits;s>>bits;string token;vector<int> masks;while(s>>token)masks.push_back(stoi(token.substr(0,token.find(':'))));if(bits==65535)
  for(int w=0;w<W;w++){U x=remaining[w];for(int m:masks)x&=chains[m][w];remaining[w]&=~x;while(x){int k=__builtin_ctzll(x);x&=x-1;ids[64*w+k]=id;ct++;}}
  id++;
 }
 cerr<<ct<<" remain "<<N-ct<<endl;
 ofstream out("rank-assignments.txt");for(int i=0;i<N;i++){array<int,9>pos{};for(int j=0;j<9;j++)pos[perms[i][j]]=j;for(int j=0;j<9;j++)out<<pos[j];out<<" "<<ids[i]<<"\n";for(int j=0;j<9;j++)out<<8-pos[j];out<<" "<<ids[i]<<"\n";}
 cout<<ct<<" canonical long rank assignments, "<<id<<" templates\n";
}

