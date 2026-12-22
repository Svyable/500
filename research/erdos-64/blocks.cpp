// Untrusted generator for the Blocks.check proof trees.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <iomanip>
#include <string>
#include <vector>
using namespace std;
using M = uint64_t;
using Code = __uint128_t;
M bit(int i) { return M(1) << i; }
int pop(M &m) {
  int i = __builtin_ctzll(m);
  m &= m - 1;
  return i;
}
string number(Code x) {
  if (x < 10) return to_string((int)x);
  return number(x / 10) + char('0' + x % 10);
}
struct Search {
  int cap, count=0, depth=0, chunk=0;
  M inc[64]{}, lines[64]{}, full=0;
  void add(int x,int y,int z) {
    M l=lines[depth]=bit(x)|bit(y)|bit(z);
    while(l) {
      int i=pop(l);
      inc[i]|=bit(depth);
      if (__builtin_popcountll(inc[i])==3) full|=bit(i);
    }
    depth++;
  }
  void undo() {
    M l=lines[--depth];
    while(l) {
      int i=pop(l);
      inc[i]^=bit(depth);
      full&=~bit(i);
    }
  }
  template<int k> M paths(int x,M points,M blocks,Code path,Code *w) const {
    M res=0,avail=inc[x]&~blocks;
    while(avail) {
      int b=pop(avail);
      M next=lines[b]&~points;
      while(next) {
        int t=pop(next);
        Code h=path+(Code(64*t+b)<<(12*(k-1)+3));
        if(k==1||k==3||k==7) {
          res|=bit(t);
          if(w && (!w[t] || (w[t]&7)>k)) w[t]=h+k;
        }
        if constexpr(k<7)
          if(inc[t]&~bit(b)) res|=paths<k+1>(t,points|bit(t),blocks|bit(b),h,w);
      }
    }
    return res;
  }
  string board(int m,int p,int low) const {
    M db=0;
    ostringstream bits;
    bits<<"0x"<<hex<<setfill('0');
    for(int i=m-1;i>=0;i--) {
      if(__builtin_popcountll(inc[i])>=2) db|=bit(i);
      bits<<setw(16)<<inc[i];
    }
    return "⟨"+to_string(m)+","+to_string(depth)+","+bits.str()+","+to_string(bit(m)-1)+","+
      to_string(db)+","+to_string(full)+","+to_string(p)+","+to_string(low)+"⟩";
  }
  string dfs(int m,int prev,int floor) {
    ++count;
    int x=prev, low=floor;
    M old=(bit(m)-1)&~full;
    if(full&bit(x)) {
      x=-1;low=0;
      int best=9999;
      for(M rem=old;rem;) {
        int i=pop(rem);
        int k=__builtin_popcountll(old&~paths<1>(i,bit(i),0,0,nullptr));
        int score=100*k-300*__builtin_popcountll(inc[i])+i;
        if(score<best){best=score;x=i;}
      }
    }
    if(x<0){cerr<<"completion\n";exit(1);}
    Code w[64]{};
    paths<1>(x,bit(x),0,0,w);
    M pool=0;
    string ws,cs;
    vector<pair<string,string>> kids;
    for(int i=0;i<min(cap,m+2);i++) {
      if(i>=low && i!=x && !(full&bit(i))){
        if(i<m && __builtin_popcountll(inc[i])==1) {
          int k=__builtin_ctzll(inc[i]);
          for(int h=low;h<i;h++)if(h!=x && inc[h]==inc[i]) {
            w[i]=8*(64*k+h);break;
          }
        }
        if(!w[i])pool|=bit(i);
      } else w[i]=0;
      if(i)ws+=',';
      ws+=number(w[i]);
    }
    while(pool){
      int y=pop(pool);
      if(y>m)break;
      M cand=pool&(bit(m+1+(y==m))-1);
      Code v[64]{};
      if(cand && y<m)paths<1>(y,bit(y),0,0,v);
      while(cand){
        int z=pop(cand);
        if(v[z])kids.emplace_back("",".ban "+number(v[z]));
        else {
          add(x,y,z);
          int next=max(m,z+1);
          kids.emplace_back(board(next,x,y+1),dfs(next,x,y+1));
          undo();
        }
      }
    }
    int j=__builtin_ctzll(inc[x]),k=63-__builtin_clzll(inc[x]);
    size_t bytes=ws.size();
    for(auto &child:kids)bytes+=child.second.size();
    while(bytes>11000){
      auto it=max_element(kids.begin(),kids.end(),[](auto &a,auto &b){
        return a.second.size()<b.second.size();
      });
      if(it==kids.end() || it->second.size()<100)break;
      bytes-=it->second.size();
      cout<<it->first<<"\n"<<it->second<<"\n";
      it->second="@"+to_string(chunk++)+"@";
      bytes+=it->second.size();
    }
    for(auto &child:kids){
      if(!cs.empty())cs+=',';
      cs+=child.second;
    }
    string s=".node "+to_string(x)+" "+to_string(j)+" "+to_string(k)+" ["+ws+"] ["+cs+"]";
    if(depth>3)return s;
    chunk++;
    cout<<board(m,prev,floor)<<"\n"<<s<<"\n";
    return "@"+to_string(chunk-1)+"@";
  }
  void run(int n){
    cap=n;
    add(0,1,3);add(1,2,4);add(0,2,5);
    dfs(6,0,0);
    cerr<<count<<" nodes, "<<chunk<<" cuts\n";
  }
};
int main(int argc,char **argv){
  assert(argc==2);
  int n=atoi(argv[1]);
  assert(6<=n&&n<=50);
  Search().run(n);
}
