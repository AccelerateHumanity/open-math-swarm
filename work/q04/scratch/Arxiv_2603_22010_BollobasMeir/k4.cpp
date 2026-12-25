// all subsets of {0,1}^4: exact optimal tour cost by one Held-Karp from each lowest vertex
#include <bits/stdc++.h>
using namespace std; int main(){ int d[16][16];for(int i=0;i<16;i++)for(int j=0;j<16;j++){int h=__builtin_popcount(i^j);d[i][j]=h*h;}
 map<int,int> top; static int dp[1<<16][16]; for(int r=0;r<16;r++){ // r = lowest vertex in S
  for(int S=1<<r;S<65536;S+=1<<r){ if((S&((1<<r)-1))||!(S>>r&1))continue; int best=1e9;
   for(int j=r;j<16;j++)if(S>>j&1){ int b=1e9; if(S==(1<<r))b=0; else if(j!=r){int R=S^(1<<j);for(int i=r;i<16;i++)if((R>>i&1)&&(i!=r||R==(1<<r)))b=min(b,dp[R][i]+d[i][j]);} dp[S][j]=b; if(b<1e9)best=min(best,b+d[j][r]);}
   if(S!=(1<<r))top[best]++; }}
 long t=0;for(auto&p:top)t+=p.second,printf("%d:%d ",p.first,p.second);printf("\ntotal %ld\n",t);}
