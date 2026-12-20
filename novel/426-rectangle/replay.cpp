// Independent finite CRT replay. No floating point, hashes or random sampling.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
void require(bool ok) { if (!ok) throw runtime_error("failed integer replay"); }
int unit(int P,int a) {
    for(int x=P/a;x<P;x+=P/a) if(x%a==1) return x;
    throw runtime_error("non-coprime factors");
}
void check(vector<int> rows,vector<int> cols,int Q,int R) {
    int m=1;
    for(int a:rows)m*=a;
    for(int b:cols)m*=b;
    require(m+1==Q*R);
    int P=m*(m+1), U=unit(P,Q), V=unit(P,R);
    vector<vector<int>> tiles,comps;
    vector<unsigned char> seen(P);
    for(int a:rows) for(int b:cols) {
        int A=unit(P,a),B=unit(P,b);
        vector<int> t,c;
        for(int x=0;x<m;x++)
            t.push_back(((m+1LL)*x+(x%a?U:0)+(x%b?V:0))%P);
        for(int u=0;u<Q;u++)for(int v=0;v<R;v++)
            c.push_back(((long long)U*u+(long long)V*v+(v?A:0)+(u?B:0))%P);
        sort(c.begin(),c.end());
        require(c.front()==0 && adjacent_find(c.begin(),c.end())==c.end());
        for(int d:c) if(d) {
            bool period=true;
            for(int x:c) if(!binary_search(c.begin(),c.end(),(x+d)%P)){
                period=false;break;
            }
            require(!period);
        }
        tiles.push_back(t); comps.push_back(c);
    }
    int passes=0,rejects=0;
    for(size_t i=0;i<tiles.size();i++)for(size_t j=0;j<comps.size();j++){
        fill(seen.begin(),seen.end(),0);
        bool ok=true;
        for(int x:tiles[i]){
            for(int y:comps[j]){
                int z=x+y; if(z>=P) z-=P;
                if(seen[z]){ok=false;break;}
                seen[z]=1;
            }
            if(!ok)break;
        }
        require(ok==(i!=j));
        if(ok)passes++;else rejects++;
    }
    cout<<"size "<<m<<" period "<<P<<" unique covers "<<passes
        <<" diagonal collisions "<<rejects<<endl;
}
int main(){
    check({2,3},{5,13},17,23);
    check({2,3},{5,7,19},13,307);
}
