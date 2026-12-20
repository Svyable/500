// search Z_v-invariant 5-uniform hypergraphs with k orbits (full orbits only) that are non-2-colorable
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int v,k; int norb=0; unsigned orb[5000]; int orbsz[5000];
uint64_t *kill; int W; // kill[o*W + w]: bit c set if coloring c (vertex v-1 fixed blue) has mono edge in orbit o
unsigned rot(unsigned s,int r){ return ((s<<r)|(s>>(v-r))) & ((1u<<v)-1); }
int main(int argc,char**argv){ v=atoi(argv[1]); k=atoi(argv[2]); int maxE=atoi(argv[3]);
 unsigned full=(1u<<v)-1; char *seen=calloc(1u<<v,1);
 for(unsigned s=0;s<=full;s++){ if(__builtin_popcount(s)!=5||seen[s]) continue; unsigned m=s; int sz=0; unsigned t=s; for(int r=0;r<v;r++){ unsigned u=rot(s,r); if(!seen[u]){seen[u]=1;sz++;} } orb[norb]=s; orbsz[norb]=sz; norb++; }
 long NC=1L<<(v-1); W=(NC+63)/64; kill=calloc((size_t)norb*W,8);
 for(int o=0;o<norb;o++){ unsigned edges[64]; int ne=0; for(int r=0;r<v;r++){unsigned u=rot(orb[o],r); int dup=0; for(int q=0;q<ne;q++) if(edges[q]==u) dup=1; if(!dup) edges[ne++]=u;}
   for(long c=0;c<NC;c++){ unsigned red=(unsigned)c; for(int q=0;q<ne;q++){ unsigned e=edges[q]; if((e&red)==e || (e&red)==0){ kill[(size_t)o*W+(c>>6)] |= 1ULL<<(c&63); break; } } } }
 fprintf(stderr,"v=%d orbits=%d\n",v,norb);
 int idx[8]; long found=0; long tried=0;
 // enumerate k-subsets of orbits with total size<=maxE
 uint64_t *acc=malloc(8*W*(k+1));
 for(int i=0;i<k;i++) idx[i]=i;
 while(1){
   int tot=0; for(int i=0;i<k;i++) tot+=orbsz[idx[i]];
   if(tot<=maxE){ tried++; int ok=1; for(int w=0;w<W;w++){ uint64_t x=0; for(int i=0;i<k;i++) x|=kill[(size_t)idx[i]*W+w]; uint64_t want = (w==W-1 && (NC&63)) ? ((1ULL<<(NC&63))-1) : ~0ULL; if(x!=want){ok=0;break;} }
     if(ok){ found++; printf("FOUND E=%d:",tot); for(int i=0;i<k;i++) printf(" %x(%d)",orb[idx[i]],orbsz[idx[i]]); printf("\n"); fflush(stdout); if(found>20) return 0; } }
   int i=k-1; while(i>=0 && idx[i]==norb-k+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<k;j++) idx[j]=idx[j-1]+1;
 }
 fprintf(stderr,"tried %ld found %ld\n",tried,found);
}
