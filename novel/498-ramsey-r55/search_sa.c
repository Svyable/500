// Simulated-annealing search residue for Atlas #498 (see README.md).
// Build: gcc -O3 -march=native -o search_sa search_sa.c -lm
// Usage: ./search_sa N SECONDS SEED free|orbit3 circ41|exoo42|x [SEG_LEN T0 T1 W4]
// Objective: number of monochromatic K5s; delta via common-neighbourhood
// triangle counts with 64-bit bitsets.  Best mono > 0 at n>=43 in all
// recorded runs: this is search residue, not a bound.
// Simulated annealing / iterated local search for (5,5) colorings.
// mode free: flip single edges. mode orbit3: flip order-3 edge-orbits (330 vars at n=45).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <math.h>
static int n; static uint64_t red[64], ALL, rngstate;
static uint64_t rnd(void){rngstate^=rngstate<<13;rngstate^=rngstate>>7;rngstate^=rngstate<<17;return rngstate;}
static double rndd(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static long triangles(uint64_t S,int color){
  long t=0;
  while(S){int w=__builtin_ctzll(S);S&=S-1;
    uint64_t T=S&(color?red[w]:(~red[w]&ALL));
    while(T){int x=__builtin_ctzll(T);T&=T-1;
      t+=__builtin_popcountll(T&(color?red[x]:(~red[x]&ALL)));}}
  return t;
}
static long mono_total(void){long s=0;
  for(int u=0;u<n;u++)for(int v=u+1;v<n;v++){int c=(red[u]>>v)&1;
    uint64_t cm=c?(red[u]&red[v]):((~red[u])&(~red[v])&ALL);
    cm&=~((1ULL<<u)|(1ULL<<v)); s+=triangles(cm,c);}
  return s/10;}
static long last_d4; static double W4=0;
static long delta_flip(int u,int v){int c=(red[u]>>v)&1;
  uint64_t R=red[u]&red[v]; R&=~((1ULL<<u)|(1ULL<<v));
  uint64_t B=(~red[u])&(~red[v])&ALL; B&=~((1ULL<<u)|(1ULL<<v));
  long rt=triangles(R,1),bt=triangles(B,0);
  last_d4 = c? ((long)__builtin_popcountll(B)-(long)__builtin_popcountll(R))
             : ((long)__builtin_popcountll(R)-(long)__builtin_popcountll(B));
  return c?(bt-rt):(rt-bt);}
static void flip(int u,int v){red[u]^=1ULL<<v;red[v]^=1ULL<<u;}
// variables: list of edges per var
static int var_edges[2000][3][2]; static int var_len[2000]; static int nvars;
static double last_dE;
static long flip_var_delta(int vi){ // flips var, returns mono5 delta; last_dE = weighted
  long d=0; double dE=0; for(int i=0;i<var_len[vi];i++){int u=var_edges[vi][i][0],v=var_edges[vi][i][1]; long dd=delta_flip(u,v); d+=dd; dE+=dd+W4*last_d4; flip(u,v);} last_dE=dE; return d;}
static double elapsed(struct timespec*t0){struct timespec nw;clock_gettime(CLOCK_MONOTONIC,&nw);
  return nw.tv_sec-t0->tv_sec+(nw.tv_nsec-t0->tv_nsec)*1e-9;}
int main(int argc,char**argv){
  n=atoi(argv[1]); double secs=atof(argv[2]); rngstate=strtoull(argv[3],0,10)|1;
  int orbit = argc>4 && !strcmp(argv[4],"orbit3");
  int circseed = argc>5 && !strcmp(argv[5],"circ41");
  int exooseed = argc>5 && !strcmp(argv[5],"exoo42");
  static const uint64_t exoo42[42]={1139573399136ULL,2500436905360ULL,1561790522080ULL,3123547570640ULL,3562820363146ULL,4114865099589ULL,2414515753773ULL,1586221114142ULL,3181056688890ULL,2030509228533ULL,2787047241731ULL,1945372390403ULL,202841631841ULL,2399245261972ULL,409566162066ULL,1774326471784ULL,1807214769546ULL,800857016419ULL,506521130131ULL,3129522453061ULL,3614406380653ULL,4149287660702ULL,74871674701ULL,1894305105695ULL,2708288572207ULL,1446286176897ULL,3162621600066ULL,2969010762834ULL,1596236953761ULL,2674997992774ULL,2049442270857ULL,4012357005076ULL,3909910581405ULL,3632353407086ULL,1184893368634ULL,2900723693109ULL,2767499215608ULL,1411929027060ULL,697785142158ULL,3684220768040ULL,2919817644725ULL,1768137696634ULL}; if(argc>9) W4=atof(argv[9]);
  ALL=(1ULL<<n)-1;
  if(!orbit){ for(int u=0;u<n;u++)for(int v=u+1;v<n;v++){var_edges[nvars][0][0]=u;var_edges[nvars][0][1]=v;var_len[nvars++]=1;} }
  else{
    int k=n/3,f=n-3*k;
    // vertex index: orbit i phase p -> 3i+p ; fixed t -> 3k+t
    for(int i=0;i<k;i++){int e[3][2]={{3*i,3*i+1},{3*i,3*i+2},{3*i+1,3*i+2}};
      memcpy(var_edges[nvars],e,sizeof e);var_len[nvars++]=3;}
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int d=0;d<3;d++){
      for(int p=0;p<3;p++){var_edges[nvars][p][0]=3*i+p;var_edges[nvars][p][1]=3*j+((p+d)%3);}
      var_len[nvars++]=3;}
    for(int t=0;t<f;t++)for(int i=0;i<k;i++){
      for(int p=0;p<3;p++){var_edges[nvars][p][0]=3*k+t;var_edges[nvars][p][1]=3*i+p;}
      var_len[nvars++]=3;}
    for(int a=0;a<f;a++)for(int b=a+1;b<f;b++){var_edges[nvars][0][0]=3*k+a;var_edges[nvars][0][1]=3*k+b;var_len[nvars++]=1;}
  }
  printf("n=%d mode=%s vars=%d\n",n,orbit?"orbit3":"free",nvars);fflush(stdout);
  struct timespec t0;clock_gettime(CLOCK_MONOTONIC,&t0);
  long global_best=1L<<60; uint64_t best_rows[64]; long segments=0,total_flips=0;
  int circD[]={1,2,3,5,7,10,13,15,16,17};
  while(elapsed(&t0)<secs){
    segments++;
    // init: fresh random, or from global best with kick, alternating
    if(segments>1 && global_best<(1L<<59) && (segments%3!=0)){
      memcpy(red,best_rows,sizeof red);
      int kick=3+(rnd()%25);
      for(int i=0;i<kick;i++) flip_var_delta(rnd()%nvars);
    }else{
      memset(red,0,sizeof red);
      if(exooseed && !orbit){
        for(int u=0;u<42&&u<n;u++) red[u]=exoo42[u]&ALL;
        for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(u>=42||v>=42){ if(rnd()&1)flip(u,v); }
        int kick=rnd()%30; for(int i=0;i<kick;i++)flip_var_delta(rnd()%nvars);
      }else if(circseed && !orbit){
        for(int u=0;u<41&&u<n;u++)for(int v=u+1;v<41&&v<n;v++){
          int d=v-u; if(d>20)d=41-d; int isr=0;
          for(int i=0;i<10;i++)if(circD[i]==d)isr=1;
          if(isr)flip(u,v);}
        for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(u>=41||v>=41){ if(rnd()&1)flip(u,v); }
        int kick=rnd()%60; for(int i=0;i<kick;i++)flip_var_delta(rnd()%nvars);
      }else{
        for(int vi=0;vi<nvars;vi++) if(rnd()&1) flip_var_delta(vi);
      }
    }
    long cur=mono_total();
    long seg_len=argc>6?atol(argv[6]):400000;
    double T0=argc>7?atof(argv[7]):1.6,T1=argc>8?atof(argv[8]):0.03;
    for(long it=0;it<seg_len;it++){
      total_flips++;
      double frac=(double)it/seg_len;
      double T=T0*pow(T1/T0,frac);
      int vi=rnd()%nvars;
      long d=flip_var_delta(vi); // tentatively flipped
      if(last_dE<=0 || rndd()<exp(-last_dE/T)){ cur+=d; }
      else { flip_var_delta(vi); } // revert (delta negated automatically)
      if(cur<global_best){
        global_best=cur;memcpy(best_rows,red,sizeof red);
        printf("n=%d %s best mono=%ld seg=%ld t=%.1fs\n",n,orbit?"orbit3":"free",cur,segments,elapsed(&t0));fflush(stdout);
        if(cur==0) goto done;
      }
      if((it&0x3FFFF)==0 && elapsed(&t0)>secs) goto done;
    }
    // verify incremental occasionally
    if(segments==1){ long rc=mono_total(); if(rc!=cur){printf("MISMATCH cur=%ld recount=%ld\n",cur,rc);return 2;} }
  }
done:
  printf("FINAL n=%d mode=%s vars=%d best_mono=%ld segments=%ld flips=%ld\n",n,orbit?"orbit3":"free",nvars,global_best,segments,total_flips);
  printf("rows=[");for(int u=0;u<n;u++)printf("%s%llu",u?",":"",(unsigned long long)best_rows[u]);printf("]\n");
  // degrees of best
  printf("red_degrees=[");for(int u=0;u<n;u++)printf("%s%d",u?",":"",__builtin_popcountll(best_rows[u]));printf("]\n");
  return 0;
}
