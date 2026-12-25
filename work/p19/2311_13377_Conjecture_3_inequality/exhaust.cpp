// All strong tournaments of order n (Hamiltonian cycle 0->1->...->n-1->0 fixed).
// s[h] = number of h-sets whose deletion leaves a strong tournament.
// Prints min over T of s[h] for every diameter d, against C(n-d+1,h); and tests
// (B): (h+1) s[h+1] >= (m-h) s[h].
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){int n=atoi(v[1]);int F=1<<n;vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});
 int M=P.size();vector<int>sets;for(int k=3;k<=n;k++)for(int S=0;S<F;S++)if(__builtin_popcount(S)==k)sets.push_back(S);
 static ll mn[16][16];memset(mn,63,sizeof mn);ll cnt[16]={0};ll bad[16][16]={{0}};
 ll C[20][20]={{0}};for(int i=0;i<20;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 vector<char> st(F);
 for(ll x=0;x<(1LL<<M);x++){int o[16]={0};for(int i=0;i<n;i++)o[i]|=1<<((i+1)%n);
  for(int b=0;b<M;b++){auto[i,j]=P[b];if(x>>b&1)o[i]|=1<<j;else o[j]|=1<<i;}
  int d=0;for(int s=0;s<n;s++){int R=1<<s,f=R,k=0;while(R!=F-1){int g=0;while(f){int u=__builtin_ctz(f);f&=f-1;g|=o[u];}f=g&~R;R|=g;k++;}d=max(d,k);}
  int s[17]={0};
  for(int S:sets){int k=__builtin_popcount(S);char r=0;
   if(k==3){int a=S;r=1;while(a){int w=__builtin_ctz(a);a&=a-1;if(__builtin_popcount(o[w]&S)!=1)r=0;}}
   else{int a=S;while(a){int w=__builtin_ctz(a);a&=a-1;int T=S&~(1<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}}
   st[S]=r;if(r)s[n-k]++;}
  cnt[d]++;int m=n-d+1;for(int h=0;h<=n-3;h++){mn[d][h]=min(mn[d][h],(ll)s[h]);if(h<n-3&&h<m&&(ll)(h+1)*s[h+1]<(ll)(m-h)*s[h])bad[d][h]++;}
 }
 for(int d=2;d<n;d++){printf("n=%d d=%d m=%d count=%lld\n",n,d,n-d+1,cnt[d]);for(int h=0;h<=n-3;h++)printf("  h=%d min s=%lld C(m,h)=%lld%s badB=%lld\n",h,mn[d][h],C[n-d+1][h],mn[d][h]<C[n-d+1][h]?" VIOL":"",bad[d][h]);}
}
