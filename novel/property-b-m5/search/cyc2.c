// Z_v-invariant, exactly 2 orbits (any sizes), total edges<=maxE; survivors approach
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int v; unsigned full;
unsigned rot(unsigned s,int r){ return ((s<<r)|(s>>(v-r))) & full; }
int orbit_edges(unsigned s, unsigned *e){ int ne=0; for(int r=0;r<v;r++){unsigned u=rot(s,r); int d=0; for(int q=0;q<ne;q++) if(e[q]==u) d=1; if(!d) e[ne++]=u;} return ne; }
static inline int killed(unsigned c, unsigned *e,int ne){ for(int q=0;q<ne;q++){ unsigned x=e[q]&c; if(x==e[q]||x==0) return 1;} return 0; }
int main(int argc,char**argv){ v=atoi(argv[1]); int maxE=atoi(argv[2]); full=(1u<<v)-1;
 // orbit reps: canonical = min rotation, contains bit0
 unsigned *reps=malloc(sizeof(unsigned)*20000); int nr=0;
 for(unsigned s=1;s<=full;s+=2){ if(__builtin_popcount(s)!=5) continue; int canon=1; for(int r=1;r<v;r++) if(rot(s,r)<s){canon=0;break;} if(canon) reps[nr++]=s; }
 fprintf(stderr,"v=%d reps=%d\n",v,nr);
 unsigned long NC=1UL<<(v-1);
 unsigned *surv=malloc(sizeof(unsigned)*NC);
 unsigned E1[64],E2[64];
 for(int a=0;a<nr;a++){ int n1=orbit_edges(reps[a],E1); if(n1>=maxE) continue;
   unsigned long ns=0; for(unsigned long c=0;c<NC;c++) if(!killed((unsigned)c,E1,n1)) surv[ns++]=(unsigned)c;
   for(int b=a+1;b<nr;b++){ int n2=orbit_edges(reps[b],E2); if(n1+n2>maxE) continue;
     // also consider rotations of second orbit relative? orbits are rotation-closed, so fixed.
     unsigned long i; for(i=0;i<ns;i++) if(!killed(surv[i],E2,n2)) break;
     if(i==ns){ printf("FOUND v=%d E=%d %x %x\n",v,n1+n2,reps[a],reps[b]); fflush(stdout);} }
 }
 fprintf(stderr,"done v=%d\n",v);
}
