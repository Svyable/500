// simulated annealing: find 5-uniform hypergraph on v vertices with E edges, no proper 2-coloring.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
int v,E; unsigned NC; uint8_t *cnt; 
unsigned *alle; int nall; int *chosen; char *inH;
uint64_t rng=88172645463325252ULL; static inline uint64_t xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
// enumerate colorings where edge mask m is mono: c ranges over [0,NC) (vertex v-1 has color 0 = 'blue' bit clear).
// mono iff (c&m)==m or (c&m)==0, c only has bits 0..v-2.
static inline void apply(unsigned m,int d, long *zeros){ // d=+1 or -1 ; update cnt and zeros count
  unsigned lowmask=NC-1; unsigned mm=m&lowmask; int hasTop = (m>>(v-1))&1;
  unsigned free=lowmask & ~mm;
  // case all 0 on m: c&mm==0 (and top vertex is 0 anyway) -> valid always
  // case all 1 on m: c&mm==mm and requires top vertex color 1: impossible if hasTop
  for(int pass=0;pass<2;pass++){
    if(pass==1 && hasTop) break;
    unsigned base = pass? mm:0;
    unsigned s=0; do { unsigned c=base|s; if(d>0){ if(cnt[c]==0) (*zeros)--; cnt[c]++; } else { cnt[c]--; if(cnt[c]==0) (*zeros)++; } s=(s-free)&free; } while(s);
  }
}
static inline long delta_add(unsigned m){ long z=0; unsigned lowmask=NC-1, mm=m&lowmask; int hasTop=(m>>(v-1))&1; unsigned free=lowmask&~mm;
  for(int pass=0;pass<2;pass++){ if(pass==1&&hasTop)break; unsigned base=pass?mm:0; unsigned s=0; do{ if(cnt[base|s]==0) z++; s=(s-free)&free;}while(s);} return -z; }
int main(int argc,char**argv){ v=atoi(argv[1]); E=atoi(argv[2]); long iters=atol(argv[3]); rng+=atoi(argv[4]); double T0=atof(argv[5]);
 NC=1u<<(v-1); cnt=calloc(NC,1);
 for(unsigned s=0;s<(1u<<v);s++) if(__builtin_popcount(s)==5) nall++;
 alle=malloc(4*nall); int k=0; for(unsigned s=0;s<(1u<<v);s++) if(__builtin_popcount(s)==5) alle[k++]=s;
 inH=calloc(nall,1); chosen=malloc(4*E);
 long zeros=NC;
 // optional init file
 if(argc>6){ FILE*f=fopen(argv[6],"r"); int i=0; unsigned m; while(i<E && fscanf(f,"%x",&m)==1){ for(int j=0;j<nall;j++) if(alle[j]==m){chosen[i++]=j; inH[j]=1; apply(m,1,&zeros);} } fclose(f); while(i<E){int j=xr()%nall; if(!inH[j]){inH[j]=1;chosen[i++]=j;apply(alle[j],1,&zeros);}} }
 else for(int i=0;i<E;){int j=xr()%nall; if(!inH[j]){inH[j]=1;chosen[i++]=j;apply(alle[j],1,&zeros);i++; i--; }}
 long best=zeros; fprintf(stderr,"init zeros %ld\n",zeros);
 for(long it=0;it<iters;it++){
   double T=T0*(1.0-(double)it/iters)+1e-9;
   int pi=xr()%E; int jo=chosen[pi]; int jn=xr()%nall; if(inH[jn]) continue;
   long z0=zeros; apply(alle[jo],-1,&zeros); long d=delta_add(alle[jn]); long znew=zeros+d;
   if(znew<=z0 || exp(-(znew-z0)/T) > (double)(xr()%1000000)/1e6){ apply(alle[jn],1,&zeros); inH[jo]=0; inH[jn]=1; chosen[pi]=jn; }
   else apply(alle[jo],1,&zeros);
   if(zeros<best){best=zeros; fprintf(stderr,"it %ld zeros %ld\n",it,zeros);} 
   if(zeros==0){ printf("FOUND v=%d E=%d:",v,E); for(int i=0;i<E;i++) printf(" %x",alle[chosen[i]]); printf("\n"); return 0; }
 }
 printf("best %ld\n",best);
}
