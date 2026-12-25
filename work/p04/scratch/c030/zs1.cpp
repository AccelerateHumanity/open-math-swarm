// Conj 1.1(i): any 2n-1 ints not div by n have I with |I| in {n,n+1}, n | sum, n^2 not | sum.
// brute force over multisets of residues mod n^2 (nondecreasing), with DP over (size,sum).
#include <bits/stdc++.h>
using namespace std;
int n,m,K; vector<int> R; vector<int> cur; long long cnt=0,bad=0;
// dp[j] = bitset of sums mod m achievable with j elements
typedef bitset<1024> B;
B rot(const B&b,int x){ return ((b<<x)|(b>>(m-x))) & ((B().set()) >> (1024-m)); }
void dfs(int start, vector<B>& dp){
  int len=cur.size();
  if(len==K){ cnt++;
    bool ok=false;
    for(int j=n;j<=n+1;j++) for(int s=n;s<m;s+=n) if(dp[j][s]) ok=true;
    if(!ok){bad++; if(bad<=5){printf("counterexample n=%d:",n); for(int x:cur)printf(" %d",x); puts("");}}
    return;}
  for(int idx=start; idx<(int)R.size(); idx++){
    int x=R[idx];
    if(len==0 && x!=1 && __gcd(x,m)==1) continue; // WLOG scaling: not exactly valid if first not unit; skip only units !=1? keep simple
    vector<B> nd=dp;
    for(int j=min(len+1,n+1);j>=1;j--) nd[j]|=rot(dp[j-1],x);
    cur.push_back(x); dfs(idx,nd); cur.pop_back();
  }
}
int main(int argc,char**argv){ n=atoi(argv[1]); m=n*n; K=2*n-1;
  for(int x=1;x<m;x++) if(x%n) R.push_back(x);
  vector<B> dp(n+2); dp[0][0]=1; dfs(0,dp);
  printf("n=%d multisets=%lld bad=%lld\n",n,cnt,bad);}
