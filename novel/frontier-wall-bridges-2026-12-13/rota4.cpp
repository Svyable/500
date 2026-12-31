// Exact F_3^4 enumeration. No floating arithmetic or external solver.
// The normalized projective-basis and signed-score bridges are in REPORT.md.
#include <array>
#include <algorithm>
#include <vector>
#include <iostream>
#include <map>
#include <stdexcept>
using namespace std;
using V=array<int,4>;
void need(bool b,const char* s){if(!b) throw runtime_error(s);}
int sign(const V& p){
  int s=1;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(p[i]>p[j])s=-s;
  return s;
}
bool perm(const V& p){V q=p;sort(q.begin(),q.end());return q==V{0,1,2,3};}
bool derange(const V& p){for(int i=0;i<4;i++)if(p[i]==i)return false;return true;}
int det(array<V,4> a){
  int d=1;
  for(int i=0;i<4;i++){
    int k=i;while(k<4&&a[k][i]==0)k++;
    if(k==4)return 0;
    if(k!=i){swap(a[k],a[i]);d=3-d;}
    int p=a[i][i];d=d*p%3;
    for(k=i+1;k<4;k++){
      int t=a[k][i]*p%3; // every nonzero element is its own inverse in F3
      for(int j=i;j<4;j++)a[k][j]=(a[k][j]+6-t*a[i][j])%3;
    }
  }
  return d;
}
int main(){
  vector<V> P,D,R;
  V p={0,1,2,3};
  do{P.push_back(p);if(derange(p))D.push_back(p);}while(next_permutation(p.begin(),p.end()));
  need(P.size()==24&&D.size()==9,"permutations");
  for(const auto& t:P){
    int c=0;
    for(const auto& u:P)for(const auto& v:P){
      int s=sign(u)*sign(v);
      for(int j=0;j<4;j++){
        V col={j,t[j],u[j],v[j]};
        if(!perm(col)){s=0;break;}
        s*=sign(col);
      }
      c+=s;
    }
    int expected=!derange(t)?0:(t[t[0]]==0?4:-2);
    need(c==expected,"signed coefficient");
  }
  for(int i=1;i<81;i++){
    int m=i;V a;
    for(int j=0;j<4;j++){a[j]=m%3;m/=3;}
    int k=0;while(a[k]==0)k++;
    if(a[k]==1)R.push_back(a);
  }
  need(R.size()==40,"projective points");
  map<int,int> hist;
  int total=0;
  for(int a=0;a<40;a++)for(int b=a+1;b<40;b++)
  for(int c=b+1;c<40;c++)for(int d=c+1;d<40;d++){
    array<V,4> B={R[a],R[b],R[c],R[d]};
    if(!det(B))continue;
    total++;
    int good=0;
    for(const auto& r:P){
      int s=0;
      for(const auto& t:D){
        int m=1;for(int j=0;j<4;j++)m*=B[r[j]][t[j]];
        s+=m;
      }
      good+=(s%3!=0);
    }
    need(good>=9,"falsified nine-score bound");
    hist[good]++;
  }
  const map<int,int> expected={{9,9449},{10,8502},{11,768},{12,11298},
    {13,3264},{14,6504},{15,6080},{16,7560},{17,2496},{18,4080},
    {19,1608},{20,1059},{21,416},{24,96}};
  need(total==63180&&hist==expected,"full enumeration histogram");
  cout<<"PASS rank-four signed coefficients and "<<total<<" bases\n";
  for(auto [k,v]:hist)cout<<k<<":"<<v<<" ";
  cout<<"\n";
}
