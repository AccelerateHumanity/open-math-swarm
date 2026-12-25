#include <bits/stdc++.h>
using namespace std; int n; unsigned long long T[100]; int used[10]; int R[10][10];
void rec(int r,int c,int row,int s){ if(c==n){ if(r==n-1){T[s]++;return;} rec(r+1,0,0,s);return;}
 for(int v=0;v<n;v++) if(!(row>>v&1)&&!(used[c]>>v&1)){used[c]|=1<<v;R[r][c]=v;rec(r,c+1,row|1<<v,s+(v>R[r-1][c]));used[c]^=1<<v;}}
int main(int a,char**b){n=atoi(b[1]);for(int i=0;i<n;i++){R[0][i]=i;used[i]=1<<i;}rec(1,0,0,0);for(int m=0;m<=(n-1)*(n-1);m++)printf("%d:%llu ",m,T[m]);puts("");}
