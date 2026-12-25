#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,m,K; vector<int> R; long long cnt=0,bad=0; u64 MASK, GOOD; vector<int> cur;
inline u64 rot(u64 b,int x){ return ((b<<x)|(b>>(m-x)))&MASK; }
void dfs(int start,int len,u64*dp){
  if(len==K){cnt++; if(!((dp[n]|dp[n+1])&GOOD)){bad++; if(bad<=5){printf("CE n=%d:",n);for(int x:cur)printf(" %d",x);puts("");}} return;}
  u64 nd[16];
  for(int idx=start;idx<(int)R.size();idx++){int x=R[idx];
    if(len==0 && x!=1 && __gcd(x,m)==1) continue;
    for(int j=0;j<=n+1;j++) nd[j]=dp[j];
    for(int j=min(len+1,n+1);j>=1;j--) nd[j]|=rot(dp[j-1],x);
    cur.push_back(x); dfs(idx,len+1,nd); cur.pop_back();}
}
int main(int c,char**v){n=atoi(v[1]);m=n*n;K=2*n-1;MASK=(m==64)?~0ULL:((1ULL<<m)-1);GOOD=0;for(int s=n;s<m;s+=n)GOOD|=1ULL<<s;
 for(int x=1;x<m;x++) if(x%n) R.push_back(x);
 u64 dp[16]={0}; dp[0]=1; dfs(0,0,dp); printf("n=%d count=%lld bad=%lld\n",n,cnt,bad);}
