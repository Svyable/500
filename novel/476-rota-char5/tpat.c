/* Exact signed Latin-square counts with prescribed diagonal.
   For each representative diagonal a (first 5 or all 6 entries),
   count Latin squares L of order 6 with L[i][i]=a[i], signed by
   eps(L) = (product of row permutation signs)(product of column
   permutation signs).  Symbol permutations preserve eps in even
   order, so the signed count depends only on the equality pattern
   of a.  Output lines: name count signed.  Runtime ~90 s. */
#include <stdio.h>
#include <string.h>
int perms[720][6]; int psign[720]; int np=0;
int cur[6]; int colmask[6]; int rowsel[6];
long long total; long long cnt;
int diag[6]; int ndiag;
void rec(int r,int srows){
 if(r==6){
   int s=srows;
   for(int c=0;c<6;c++){int col[6]; for(int i=0;i<6;i++)col[i]=perms[rowsel[i]][c];
     int inv=0; for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(col[i]>col[j])inv++;
     if(inv%2)s=-s;}
   total+=s; cnt++; return;}
 for(int pi=0;pi<np;pi++){
   if(r<ndiag && perms[pi][r]!=diag[r]) continue;
   int ok=1; for(int c=0;c<6;c++) if(colmask[c]>>perms[pi][c]&1){ok=0;break;}
   if(!ok)continue;
   for(int c=0;c<6;c++)colmask[c]|=1<<perms[pi][c];
   rowsel[r]=pi; rec(r+1,srows*psign[pi]);
   for(int c=0;c<6;c++)colmask[c]&=~(1<<perms[pi][c]);
 }
}
void gen(int pos,int used){
 if(pos==6){int inv=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(cur[i]>cur[j])inv++;
   memcpy(perms[np],cur,sizeof cur); psign[np]=inv%2?-1:1; np++; return;}
 for(int v=0;v<6;v++)if(!(used>>v&1)){cur[pos]=v;gen(pos+1,used|1<<v);}
}
int main(){
 gen(0,0);
 struct{const char*n;int a[6];int nd;} cases[]={
  {"5:5",{0,0,0,0,0,-1},5},{"5:4+1",{0,0,0,0,1,-1},5},{"5:3+2",{0,0,0,1,1,-1},5},
  {"5:3+1+1",{0,0,0,1,2,-1},5},{"5:2+2+1",{0,0,1,1,2,-1},5},{"5:2+1+1+1",{0,0,1,2,3,-1},5},
  {"5:1^5",{0,1,2,3,4,-1},5},
  {"6:6",{0,0,0,0,0,0},6},{"6:5+1",{0,0,0,0,0,1},6},{"6:4+2",{0,0,0,0,1,1},6},
  {"6:4+1+1",{0,0,0,0,1,2},6},{"6:3+3",{0,0,0,1,1,1},6},{"6:3+2+1",{0,0,0,1,1,2},6},
  {"6:3+1+1+1",{0,0,0,1,2,3},6},{"6:2+2+2",{0,0,1,1,2,2},6},{"6:2+2+1+1",{0,0,1,1,2,3},6},
  {"6:2+1+1+1+1",{0,0,1,2,3,4},6},{"6:1^6",{0,1,2,3,4,5},6},
 };
 for(unsigned k=0;k<sizeof(cases)/sizeof(cases[0]);k++){
   ndiag=cases[k].nd; memcpy(diag,cases[k].a,sizeof diag);
   memset(colmask,0,sizeof colmask); total=0;cnt=0; rec(0,1);
   printf("%s count=%lld signed=%lld\n",cases[k].n,cnt,total); fflush(stdout);
 }
 return 0;
}
