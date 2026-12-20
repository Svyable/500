// Read a proof tree on stdin. No optimization or floating point.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <stdexcept>
using namespace std;
using Row=array<int,57>;
vector<Row> rows;
vector<int> triples;
long long branches=0,leaves=0;
void require(bool ok){if(!ok)throw runtime_error("invalid proof");}
template<class Func>void add(int rhs,Func term){
 Row r{};int e=0;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(j!=i)r[e++]=term(i,j);
 r[56]=rhs;rows.push_back(r);
}
bool member(int s,int i){return (s&(1<<i))!=0;}
void visit(){
 char op;require(bool(cin>>op));
 if(op=='B'){
  ++branches;int t;require(bool(cin>>t)&&t>=0&&t<56&&rows.size()<130);
  int s=triples[t];
  for(int c=0;c<8;c++)if(!member(s,c)){
   add(1,[&](int i,int j){return member(s,i)||(i!=c&&member(s,j));});
   visit();rows.pop_back();
  }
  return;
 }
 require(op=='L');++leaves;
 long long total[57]={};
 for(int n=0;;n++){
  int k;require(bool(cin>>k));if(k==-1)break;
  require(n<56&&k>=0&&k<int(rows.size()));
  long long d;require(bool(cin>>d)&&d>=0&&d<=1000000000000LL);
  for(int j=0;j<=56;j++)total[j]+=d*rows[k][j];
 }
 require(total[56]>0);
 for(int j=0;j<56;j++)require(100*total[j]>=51*total[56]);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 for(int k=0;k<7;k++)add(0,[&](int i,int){return (i==k+1)-(i==k);});
 for(int s=0;s<256;s++)if(__builtin_popcount(s)==3){
  triples.push_back(s);int k=0;while(member(s,k))++k;
  add(1,[&](int i,int j){return int(member(s,i)||member(s,j))-(i==k);});
 }
 visit();cin>>ws;require(cin.eof());
 cout<<"Verified 51/100 with "<<branches<<" branches and "<<leaves<<" leaves\n";
}
