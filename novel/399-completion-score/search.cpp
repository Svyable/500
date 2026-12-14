// Optional floating-point witness generator. The integer verifier takes precedence.
#include <algorithm>
#include <array>
#include <cmath>
#include <ctime>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr double N=43589145600., DEN=1.e9;
using V=array<double,4>;
using Cell=array<V,4>;
struct Entry {int a,b,c,d,k;double cnt;};
vector<Entry> terms;
int n;
bool basecase;
double U,A,B,J,G;
double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3];}
struct Stat {V z,zt; double c;};
struct Tab {
 double t,lt;
 vector<Stat> data;
 Tab(long long T){
    t=T/DEN;lt=log(t);
    map<V,pair<double,double>> agg;
    for(auto [a,b,c,d,k,cnt]:terms){
        if(n==2 && (b||d))continue;
        V z=n==2?V{0.,double(c),0.,0.}:V{0.,double(b),double(c),double(d)};
        double v=cnt/(n==2?N:N*N)*pow(t,-k);
        auto &p=agg[z];p.first+=v;p.second-=k*v;
    }
    for(auto &[z,p]:agg)data.push_back(Stat{z,V{p.second/p.first},p.first});
 }
};
map<long long,Tab> tables;
struct Res{double f=0.,dt=0.;V gr{};Cell hess{};};
Res evaluate(V h,V x,Tab& tab,int group){
    Res r;
    auto eval=[&](double scale,int deg){
        double s=0.,st=0.;V g{};Cell H{};
        if(!group){
           double pw[4][15];
           for(int i=1;i<n;++i){
              double w=exp(x[i]);pw[i][0]=1.;
              for(int j=1;j<=14;++j)pw[i][j]=pw[i][j-1]*w;
           }
           for(const auto &e:tab.data){
              const auto &z=e.z;
              double b=e.c*pw[1][int(z[1])];
              if(n==4)b*=pw[2][int(z[2])]*pw[3][int(z[3])];
              s+=b;st+=b*e.zt[0];
              for(int i=1;i<n;++i){
                 double y=z[i]*b;g[i]+=y;
                 for(int j=1;j<=i;++j)H[i][j]+=z[j]*y;
              }
           }
        } else{
           for(int i=0;i<n;++i){
             double c=(i?8.:1.)/(n==2?9.:81.);
             int k=(n==2?i==1:i>=2)?(basecase?37+deg:76+2*deg):0;
             double b=exp(deg*x[i]+(1-deg)*log(c)+k*tab.lt);
             s+=b;st+=k*b;g[i]=b*deg;H[i][i]=b*deg*deg;
           }
        }
        r.f+=scale*log(s);r.dt+=scale*st/s;
        for(int i=1;i<n;++i){
            r.gr[i]+=scale*g[i]/s;
            for(int j=1;j<=i;++j)r.hess[i][j]+=scale*(H[i][j]/s-g[i]*g[j]/(s*s));
        }
    };
    if(!group)eval(U/14,14);
    else{eval(A,2);eval(B,3);}
    r.f-=U*dot(h,x);
    for(int i=1;i<n;++i)r.gr[i]-=U*h[i];
    return r;
}
Res solve(V h,V &x,Tab &t,int group){
    Res r=evaluate(h,x,t,group);
    for(int k=0;k<18;++k){
        Cell a=r.hess;V b=r.gr;
        for(int i=1;i<n;i++){
            a[i][i]+=1e-12;
            for(int j=1;j<i;++j)a[j][i]=a[i][j];
        }
        for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){
            double m=a[j][i]/a[i][i];
            for(int l=i;l<n;l++)a[j][l]-=m*a[i][l];
            b[j]-=m*b[i];
        }
        double grad=0.;
        for(int i=n-1;i>0;i--){
           for(int j=i+1;j<n;j++)b[i]-=a[i][j]*b[j];
           b[i]/=a[i][i];grad=max(grad,abs(b[i]));
        }
        if(grad<1e-6)break;
        double step=min(1.,2./grad);V y{};
        Res q;
        while(true){
           for(int i=1;i<n;i++)y[i]=clamp(x[i]-step*b[i],-14.,14.);
           q=evaluate(h,y,t,group);
           if(q.f<r.f+1e-13||step<1e-6)break;
           step*=.5;
        }
        if(q.f>r.f+1e-13)break;
        x=y;r=q;
    }
    return r;
}
struct Witness {V w{},v{};long long t=0;double val=1e10;};
vector<long long> ts;
double worst=-1.;int leaves=0;
void cut(Cell cells,int depth){
    V h{};for(int i=0;i<n;i++)for(int j=0;j<n;j++)h[i]+=cells[j][i]/n;
    V w{},v{};for(int i=1;i<n;i++){
        w[i]=0.55*log(h[i]/h[0]); v[i]=log(8.)*(1-1/U)+log(h[i]/h[0])/U;
    }
    Witness best;
    int l=0,r=ts.size()-1,m=0;
    while(l<=r){
        auto T=ts[m];auto &t=tables.try_emplace(T,T).first->second;
        auto s1=solve(h,w,t,0),s2=solve(h,v,t,1);
        V z{};for(int i=1;i<n;i++)z[i]=w[i]+v[i];
        double core=s1.f+s2.f-J*t.lt+U*dot(h,z)+(n==2?4:8)*log(G);
        double val=-1e50;
        for(int k=0;k<n;k++){
            auto p=cells[k];double q=0.;
            for(int i=0;i<n;i++)if(p[i]>0)q+=p[i]*(log(p[i])-z[i]);
            val=max(val,core+U*q);
        }
        if(val<best.val)best={w,v,T,val};
        if(best.val< -1e-9)break;
        if((s1.dt+s2.dt-J)*(n==2?-1.:1.)>0)r=m-1;else l=m+1;
        m=(l+r)/2;
    }
    if(best.val< -1e-9){
       cout<<"W "<<best.t;
       for(auto x:{best.w,best.v})for(int i=1;i<n;i++)cout<<" "<<llround(DEN*exp(x[i]));
       cout<<"\n";worst=max(worst,best.val);leaves++;
       if(leaves%10000==0)cerr<<leaves<<" leaves, depth "<<depth<<" time "<<(double)clock()/CLOCKS_PER_SEC<<endl;
       return;
    }
    if(depth>=82 || leaves>300000){
       cerr<<setprecision(12)<<"failed depth "<<depth<<" best "<<best.val<<" tilt "<<best.t<<" h ";for(auto x:h)cerr<<x<<" ";cerr<<endl;exit(2);
    }
    double large=-1.;int a=-1,b=-1;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        double d=0;
        for(int z=0;z<n;++z)d+=pow(sqrt(cells[i][z])-sqrt(cells[j][z]),2);
        if(d>large){a=i;b=j;large=d;}
    }
    cout<<"S "<<a<<" "<<b<<"\n";
    V mid{};for(int i=0;i<n;i++)mid[i]=(cells[a][i]+cells[b][i])*.5;
    Cell sub=cells;sub[a]=mid;cut(sub,depth+1);
    cells[b]=mid;cut(cells,depth+1);
}
int main(int argc,char **argv){
  ios::sync_with_stdio(false); cin.tie(nullptr);
  basecase=argc>1;
  U=basecase?2.709071697:6527./2408;A=3-U;B=U-2;J=basecase?14.873214614:30.5948674;G=basecase?1.162583217:1.162585135;
  Entry v;
  while(cin>>v.a>>v.b>>v.c>>v.d>>v.k>>v.cnt){if(basecase)v.k=0;terms.push_back(v);}
  for(n=2;n<=4;n+=2){
    ts.clear();tables.clear();worst=-1;leaves=0;
    int sign=n==2?-1:1;
    auto add=[&](double x){ts.push_back(llround(exp(sign*x/(basecase?37+U:76+2*U))*DEN));};
    for(int i=0;i<=32;i++)add(.125*i);
    for(int i=5;i<=14;++i)add(i);
    if(n==2){for(int i=146;i<=160;i++)add(.01*i);add(basecase?1.528260272:1.52301639);}
    else{for(int i=1;i<65;i++)add(.005*i);add(basecase?.085669188:.085526817);}
    sort(ts.begin(),ts.end());if(sign<0)reverse(ts.begin(),ts.end());
    Cell c{};c[0][0]=1;
    for(int i=1;i<n;i++)for(int j=1;j<=i;j++)c[i][j]=1./i;
    cut(c,0);
    cerr<<"n="<<n<<" leaves="<<leaves<<" worst="<<worst<<" time="<<(double)clock()/CLOCKS_PER_SEC<<endl;
  }
}
