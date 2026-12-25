// min (number of distinct abelian squares - F) by number of runs, over all binary words of each length <= N with A,B>=4
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std; int N;int pre[64];unsigned char w[64];short lcs[64][64];int mn[64][64];
void rec(int L,int sq,int runs){int B=pre[L],A=L-B;if(A>=4&&B>=4)mn[L][runs]=min(mn[L][runs],sq-(A+2)/4-(B+2)/4);if(L==N)return;
 for(int c=0;c<2;c++){if(!L&&c)continue;int M=L+1;w[M]=c;pre[M]=pre[L]+c;int r=0;lcs[M][0]=0;for(int j=1;j<=L;j++){int v=w[j]==c?lcs[L][j-1]+1:0;lcs[M][j]=v;r=max(r,v);}lcs[M][M]=0;
  int t=sq;for(int m=r/2+1;2*m<=M;m++)t+=(pre[M]+pre[M-2*m]==2*pre[M-m]);rec(M,t,runs+(L==0||w[L]!=c));}}
int main(int c,char**v){N=atoi(v[1]);for(auto&x:mn)for(int&y:x)y=99;rec(0,0,0);for(int L=8;L<=N;L++){printf("n=%d:",L);for(int r=2;r<=L;r++)if(mn[L][r]<99)printf(" %d:%d",r,mn[L][r]);puts("");}}
