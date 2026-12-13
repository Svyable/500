#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int V[6][6][6]; // row i, label j, coord k, mod5
int assign[6][6]; // row i col c -> label, -1 unassigned; row0 fixed identity
int used[6]; // mask labels per row
long long nodes=0;
// column basis: echelon basis vectors basis[col][pivot][coord], has[col][pivot]
int hasb[6][6]; int bas[6][6][6];
int inv5(int a){return a==1?1:a==2?3:a==3?2:4;}
// try add vec to column col; if independent, update basis and return 1 else 0 (basis unchanged on fail? we work on copy in caller for MRV test; here assume copy semantics via snapshot)
int try_add(int col,int vec[6]){
  int v[6]; memcpy(v,vec,sizeof v);
  for(int p=0;p<6;p++) if(hasb[col][p] && v[p]){
    int f=v[p]*inv5(bas[col][p][p])%5;
    for(int k=0;k<6;k++) v[k]=(v[k]-f*bas[col][p][k])%5;
  }
  int piv=-1; for(int k=0;k<6;k++){v[k]=(v[k]%5+5)%5; if(v[k]&&piv<0)piv=k;}
  if(piv<0) return 0;
  hasb[col][piv]=1; memcpy(bas[col][piv],v,sizeof v); return 1;
}
int feasible(int i,int c,int j){
  int sh[6][6], sb[6][6][6];
  memcpy(sh,hasb,sizeof sh); memcpy(sb,bas,sizeof sb);
  int ok=try_add(c,V[i][j]);
  memcpy(hasb,sh,sizeof sh); memcpy(bas,sb,sizeof sb);
  return ok;
}
int rec(int filled){
  nodes++;
  if(filled==36) return 1;
  // MRV: unassigned cell (i,c), i>=1, fewest feasible labels
  int bi=-1,bc=-1,bcount=100; int blabels[6];
  for(int i=1;i<6;i++) for(int c=0;c<6;c++) if(assign[i][c]<0){
    int cnt=0; int labs[6];
    for(int j=0;j<6;j++) if(!(used[i]>>j&1) && feasible(i,c,j)) labs[cnt++]=j;
    if(cnt==0) return 0;
    if(cnt<bcount){bcount=cnt;bi=i;bc=c;memcpy(blabels,labs,sizeof labs); if(cnt==1) goto chosen;}
  }
  chosen:;
  for(int t=0;t<bcount;t++){
    int j=blabels[t];
    int sh[6][6], sb[6][6][6];
    memcpy(sh,hasb,sizeof sh); memcpy(sb,bas,sizeof sb);
    assign[bi][bc]=j; used[bi]|=1<<j;
    if(!try_add(bc,V[bi][j])){fprintf(stderr,"internal error\n");exit(1);}
    if(rec(filled+1)) return 1;
    assign[bi][bc]=-1; used[bi]&=~(1<<j);
    memcpy(hasb,sh,sizeof sh); memcpy(bas,sb,sizeof sb);
  }
  return 0;
}
int main(){
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=0;k<6;k++) if(scanf("%d",&V[i][j][k])!=1) return 2;
  for(int i=0;i<6;i++){used[i]=0; for(int c=0;c<6;c++)assign[i][c]=-1;}
  memset(hasb,0,sizeof hasb);
  for(int c=0;c<6;c++){assign[0][c]=c; used[0]|=1<<c; if(!try_add(c,V[0][c])){printf("row0 not basis\n");return 3;}}
  int ok=rec(6);
  printf("%s nodes=%lld\n",ok?"SAT":"UNSAT",nodes);
  if(ok) for(int i=0;i<6;i++){for(int c=0;c<6;c++)printf("%d ",assign[i][c]);printf("\n");}
  return 0;
}
