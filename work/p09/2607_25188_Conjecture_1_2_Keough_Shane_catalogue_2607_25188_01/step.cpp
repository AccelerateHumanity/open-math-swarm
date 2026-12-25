// reads graph6 (n<=62, one char size). For each graph, computes for every v:
// f_v = #sets containing v with a common neighbour, in G plus in complement;
// new_v = #subsets of N(v) without common neighbour other than v, G plus complement.
// Checks induction step: exists v with f_v (+new_v) >= T(n)-T(n-1).
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(){string s;long tot=0,bf=0,bn=0,bt=0;while(cin>>s){int n=s[0]-63;vector<u>N(n,0),M(n,0);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){N[i]|=1u<<j;N[j]|=1u<<i;}
 u F=(1u<<n)-1;for(int i=0;i<n;i++)M[i]=F&~N[i]&~(1u<<i);
 vector<long>f(n,0),w(n,0);long W=0;
 for(int c=0;c<2;c++){auto&A=c?M:N;vector<u>cn(1u<<n);cn[0]=F;for(u S=1;S<=F;S++){cn[S]=cn[S&(S-1)]&A[__builtin_ctz(S)];}
  for(u S=0;S<=F;S++)if(cn[S]){W++;for(int v=0;v<n;v++)if(S>>v&1)f[v]++;if(!(cn[S]&(cn[S]-1)))w[__builtin_ctz(cn[S])]++;}}
 long need=(n%2==0)?(1L<<(n/2)):(2L<<(n/2));
 long T=2*((1L<<(n/2))+(1L<<((n+1)/2))-2);
 bool a=false,b=false;for(int v=0;v<n;v++){a|=f[v]>=need;b|=f[v]+w[v]>=need;}
 tot++; if(W<T)bt++; if(!a)bf++; if(!b)bn++;
 if(!a){printf("%s %s W-T=%ld deg/f/new(need %ld):",s.c_str(),b?"okwithnew":"FAIL",W-T,need);for(int v=0;v<n;v++)printf(" %d/%ld/%ld",__builtin_popcount(N[v]),f[v],w[v]);puts("");}
 }fprintf(stderr,"tot %ld violating %ld nof %ld fail %ld\n",tot,bt,bf,bn);}
