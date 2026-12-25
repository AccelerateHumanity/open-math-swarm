#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned u32;
// T[u] = out-mask. N[s][e] = # simple directed paths s->e (s!=e)
static ll dp[1<<16][16]; 
static void paths(int n,const u32*T,ll N[16][16]){
 for(int s=0;s<n;s++){ for(int e=0;e<n;e++)N[s][e]=0;
  u32 full=(1u<<n)-1,rest=full&~(1u<<s);
  // enumerate masks not containing s
  memset(dp[0],0,sizeof dp[0]);
  u32 m=0; do{ if(m){ ll*D=dp[m]; for(u32 a=m;a;a&=a-1){int e=__builtin_ctz(a);u32 p=m&~(1u<<e);ll c=0;
     if(!p)c=T[s]>>e&1; else {for(u32 b=p;b;b&=b-1){int f=__builtin_ctz(b); if(T[f]>>e&1)c+=dp[p][f];}}
     D[e]=c;N[s][e]+=c;}}
   m=(m-rest)&rest;}while(m);
 }}
static bool strongT(int n,const u32*T){ // scores: sum of smallest k scores > C(k,2)
 int d[16];for(int i=0;i<n;i++)d[i]=__builtin_popcount(T[i]);sort(d,d+n);int s=0;
 for(int k=1;k<n;k++){s+=d[k-1];if(s==k*(k-1)/2)return false;}return true;}
