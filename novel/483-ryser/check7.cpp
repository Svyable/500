// Enumerate every reduced completion of four representative row pairs.
// A simultaneous column and symbol permutation conjugates the second row.
// Choose the first two rows before reducing the first column by row order.
#include <array>
#include <cstdio>
#include <cstdlib>
using Row = std::array<int,7>;
constexpr int all = 127;
Row board[7], used, covered, path;
int squares, fullrow, fullcol, tests, avoiders;
void trans(int i, int cols, int syms) {
    if (i == 7) {
        for (int k=0;k<7;k++) covered[k] |= 1<<path[k];
        return;
    }
    for (int m=cols; m; m&=m-1) {
        int j=__builtin_ctz(m), b=1<<board[i][j];
        if (syms & b) {
            path[i]=j;
            trans(i+1,cols^(1<<j),syms^b);
        }
    }
}
void avoid(int i,int cols,int syms) {
    if(i==7) {
        tests++;
        if(__builtin_popcount(syms)==6) {
            if(!avoiders) {
                for(auto row:board) { for(int x:row) std::printf("%d",x); std::puts(""); }
                for(int x:path) std::printf("%d",x);
                std::puts("");
            }
            avoiders++;
        }
        return;
    }
    for(int m=cols & ~covered[i];m;m&=m-1) {
        int j=__builtin_ctz(m);
        path[i]=j;
        avoid(i+1,cols^(1<<j),syms|(1<<board[i][j]));
    }
}
void check() {
    squares++;
    covered.fill(0);
    trans(0,all,all);
    int common=all;
    for (int mask:covered) {
        if(!mask) std::abort();
        if(mask==all) {fullrow++; return;}
        common &= mask;
    }
    if(common) {fullcol++; return;}
    avoid(0,all,0);
}
void fill(int i,int j,int options) {
    if(i==7) {check();return;}
    if(j==7) {fill(i+1,1,i==6 ? 0 : all^(1<<(i+1)));return;}
    for(int m=options & ~used[j];m;m&=m-1) {
        int s=__builtin_ctz(m);
        board[i][j]=s;
        used[j]|=1<<s;
        fill(i,j+1,options^(1<<s));
        used[j]^=1<<s;
    }
}
int main(){
    int total=0, candidates=0;
    for(Row second : {Row{1,2,3,4,5,6,0}, Row{1,2,3,4,0,6,5},
                      Row{1,2,3,0,5,6,4}, Row{1,2,0,4,3,6,5}}) {
        for(int i=0;i<7;i++){
            board[i][0]=board[0][i]=i;
            board[1][i]=second[i];
            used[i]=(1<<i)|(1<<second[i]);
        }
        squares=fullrow=fullcol=tests=avoiders=0;
        fill(2,1,all^4);
        if (avoiders) return 1;
        total+=squares; candidates+=tests;
        std::printf("%d completions, %d row, %d extra column, %d avoiding candidates, %d one-hole misses\n",squares,fullrow,fullcol,tests,avoiders);
    }
    return (total==219584 && candidates==25168) ? 0 : 1;
}
