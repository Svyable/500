/* Independent exact replay with ordered histories. The low four bits of
   each column store the original role. Higher bits store its observed
   incidence string. Sorting the columns merges exactly isomorphic ordered
   prefixes. At a leaf we count all offline permutations. At each return
   average over permutations inside each still-indistinguishable block.
   This randomizes the hidden positions of the previously used labels.
   For a given size of used subset, every such subset occurs equally often.
   All divisions are checked. */
#include <assert.h>
#include<stdio.h>
#include<string.h>
int n,N,F,cnt,g[9],pc[256];
typedef struct {int r,next,head;long long w;} Node;
Node t[550000];
void build(int v,int left,int *cols,long long w){
 if(!left){t[v].w+=w;return;}
 for(int l=left;l;l&=l-1){
 int r=g[__builtin_ctz(l)],c[8],mask=0;
 for(int i=0;i<n;i++){
 int x=cols[i]+(cols[i]&~15)+16*((r>>(cols[i]&15))&1),j=i;
 while(j&&c[j-1]>x){c[j]=c[j-1];j--;}c[j]=x;
 }
 for(int i=0;i<n;i++)mask|=((c[i]>>4)&1)<<i;
 int u=t[v].head;while(u&&t[u].r!=mask)u=t[u].next;
 if(!u){u=++cnt;assert(cnt<550000);t[u]=(Node){mask,t[v].head,0,0};t[v].head=u;}
 build(u,left^(l&-l),c,w);
 }
}
typedef long long ll;
/* Bit i of eq marks equality of columns i and i+1. */
void dp(int v,int eq,ll*a){
 memset(a,0,N*sizeof(ll));ll b[256];
 if(!t[v].head)return;
 for(int u=t[v].head;u;u=t[u].next){
 int r=t[u].r;
 dp(u,eq&~(r^(r>>1)),b);
 t[v].w+=t[u].w;
 for(int m=0;m<N;m++){
 ll x=b[m];
 for(int l=r&~m;l;l&=l-1){ll y=b[m|(l&-l)]+t[u].w;if(y>x)x=y;}
 a[m]+=x;
 }
 }
 for(int i=0;i<n;){
 int j=i;while(eq>>j&1)j++;
 int mask=(2<<j)-(1<<i);
 if(i<j)for(int m=0;m<N;m++)if(!(m&mask)){
 ll s[9]={};int d[9]={};
 for(int z=mask;z;z=(z-1)&mask){int k=pc[z];s[k]+=a[m|z];d[k]++;}
 for(int z=mask;z;z=(z-1)&mask){int k=pc[z];if(s[k]%d[k])__builtin_abort(); a[m|z]=s[k]/d[k];}
 }
 i=j+1;
 }
}

int main(void){
 const int variants[][3]={{1569,22,41},{1280,19,44},{640,21,42},
                          {144,19,48},{144,19,36}};
 int c[]={0,1,2,3,4,5,6,7};
 n=8;N=256;F=40320;
 for(int i=0;i<N;i++)pc[i]=__builtin_popcount(i);
 for(int i=0;i<5;i++){
   int rows[]={1,3,5,10,variants[i][1],variants[i][2],127,255};
   memcpy(g,rows,sizeof rows);
   build(0,N-1,c,(ll)variants[i][0]*F);
 }
 ll a[256];dp(0,N/2-1,a);
 printf("%lld / %lld\n",a[0],n*t[0].w);
 assert(a[0]==39929274737248LL && n*t[0].w==49122223718400LL);
}
