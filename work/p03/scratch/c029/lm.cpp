// reads graph6 (n<=10) from stdin; writes edge count + LM coefs (int64) binary
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n,adj[12],d[12]; ll C[1<<11][12]; unsigned char ok[1<<11];
void rec(int S){ if(ok[S])return; ok[S]=1; ll*r=C[S]; memset(r,0,sizeof(ll)*12);
 if(!S){r[0]=1;return;} int v=__builtin_ctz(S),A=S&(S-1); int k=__builtin_popcount(A); rec(A);
 for(int i=0;i<=k;i++){r[i+1]+=C[A][i]; r[i]-=d[v]*C[A][i];}
 for(int t=adj[v]&A;t;t&=t-1){int B=A&~(t&-t);rec(B);for(int i=0;i<k;i++)r[i]-=C[B][i];}}
int main(){char s[64];while(fgets(s,64,stdin)){n=s[0]-63;memset(adj,0,sizeof adj);int b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((s[1+b/6]-63)>>(5-b%6)&1)adj[i]|=1<<j,adj[j]|=1<<i;
 for(int i=0;i<n;i++)d[i]=__builtin_popcount(adj[i]); memset(ok,0,1<<n); rec((1<<n)-1); fwrite(C[(1<<n)-1],8,n,stdout);}}
