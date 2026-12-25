// Exact subset DP. Tree = chain of l vertices above T_m. cov[Y] = set of targets onto which Y can be cleared
// (Y split into parts P, P stackable on u, |P| = dist(u,target)). Bits 0..n-1: tree vertices; bits 24+d: outside target
// at distance d from the root of T_m reached through the top of the chain.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef unsigned u32;
int main(int c,char**a){int m=atoi(a[1]),l=atoi(a[2]);int b=(1<<(m+1))-1,n=b+l;
 vector<int> par(n),dep(n);for(int i=0;i<b;i++){par[i]=i?(i-1)/2:(l?b:-1);dep[i]=i?dep[(i-1)/2]+1:0;}
 for(int i=0;i<l;i++){par[b+i]=i+1<l?b+i+1:-1;dep[b+i]=-1-i;}
 vector<vector<int>> D(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++){int x=i,y=j,s=0;while(x!=y){if(dep[x]>dep[y])x=par[x];else y=par[y];s++;}D[i][j]=s;}
 vector<vector<U>> L(n,vector<U>(n+1,0));for(int u=0;u<n;u++)for(int k=1;k<=n;k++){for(int v=0;v<n;v++)if(D[u][v]==k)L[u][k]|=1ull<<v;int d=k-dep[u];if(d>l&&d<40)L[u][k]|=1ull<<(24+d);}
 u32 F=1u<<n;vector<U> cov(F),la(F);vector<u32> st(F);U vm=(1ull<<n)-1;cov[0]=~0ull;
 for(u32 X=1;X<F;X++){int k=__builtin_popcount(X);u32 s=0;for(u32 t=X;t;t&=t-1){int v=__builtin_ctz(t);if(cov[X^(1u<<v)]>>v&1)s|=1u<<v;}st[X]=s;
  U z=0;for(u32 t=s;t;t&=t-1)z|=L[__builtin_ctz(t)][k];z&=~(U)X;la[X]=z;
  u32 lo=X&-X,R=X^lo;U r=0;for(u32 Q=R;;Q=(Q-1)&R){r|=la[Q|lo]&cov[R^Q];if(!Q)break;}cov[X]=r;}

 // inner target s: sizes v=|X| (X cleared onto s) -> set of d such that the rest is clearable outward at distance d
 for(int s=0;s<n;s++){ if(l==0&&s!=0&&(s&(s+1)))continue; map<int,U> R; for(u32 X=0;X<F;X++)if(!(X>>s&1)&&(cov[X]>>s&1)){U y=cov[(F-1)^X^(1u<<s)]>>24;R[__builtin_popcount(X)]|=y;}
  printf("m=%d l=%d s=%d(dep%d):",m,l,s,dep[s]);for(auto&p:R){printf(" %d:{",p.first);for(int d=l+1;d<16;d++)if(p.second>>d&1)printf("%d,",d);printf("}");}puts("");}
 for(int d1=l+1;d1<=l+7;d1++)for(int d2=d1;d2<=l+7;d2++){U z=0;for(u32 X=0;X<F;X++)if((cov[X]>>(24+d1)&1)&&(cov[(F-1)^X]>>(24+d2)&1))z|=1ull<<__builtin_popcount(X);printf("l=%d two outer %d,%d:",l,d1,d2);for(int k=0;k<=n;k++)if(z>>k&1)printf(" %d",k);puts("");}
}
