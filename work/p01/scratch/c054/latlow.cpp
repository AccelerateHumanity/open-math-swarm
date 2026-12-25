// low tail of T_n(m): Latin squares, first row identity, total ascents <= B
#include <bits/stdc++.h>
using namespace std; int n,B; unsigned long long T[200]; int used[12]; int R[12][12];
void rec(int r,int c,int row,int s,int a){ // a = ascents so far in this row
 if(s+(n-1-r)+(a?0:1)>B) return;
 if(c==n){ if(r==n-1){T[s]++;return;} rec(r+1,0,0,s,0);return;}
 for(int v=0;v<n;v++) if(!(row>>v&1)&&!(used[c]>>v&1)){used[c]|=1<<v;R[r][c]=v;int u=v>R[r-1][c];rec(r,c+1,row|1<<v,s+u,a+u);used[c]^=1<<v;}}
int main(int a,char**b){n=atoi(b[1]);B=n-1+atoi(b[2]);for(int i=0;i<n;i++){R[0][i]=i;used[i]=1<<i;}rec(1,0,0,0,0);printf("n=%d ",n);for(int m=n-1;m<=B;m++)printf("%d:%llu ",m,T[m]);puts("");}
