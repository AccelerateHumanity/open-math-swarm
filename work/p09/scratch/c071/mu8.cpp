// weighted-bond Moebius polynomial and h-polynomial of graph associahedron for connected graphs (graph6 on stdin)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<ll> P;
int n; 
P mul(const P&a,const P&b){P r(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];return r;}
void add(P&a,const P&b,ll c=1){if(a.size()<b.size())a.resize(b.size(),0);for(size_t i=0;i<b.size();i++)a[i]+=c*b[i];}
int main(){string s;ll cnt=0,bu=0,bl=0,bg=0,bneg=0,brr=0;while(cin>>s){n=s[0]-63;vector<int>adj(n,0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++){if(((s[1+k/6]-63)>>(5-k%6))&1){adj[i]|=1<<j;adj[j]|=1<<i;}}
 int N=1<<n;vector<char>con(N,0);for(int S=1;S<N;S++){int c=S&-S,p=0;while(c!=p){p=c;for(int i=0;i<n;i++)if(c>>i&1)c|=adj[i]&S;}con[S]=c==S;}
 // F[S][m]: partitions of S in m connected blocks product mu
 vector<vector<P>>F(N,vector<P>(n+1));vector<P>mu(N),h(N);F[0][0]={1};h[0]={1};
 vector<P> t1(n+1);t1[0]={1};for(int i=1;i<=n;i++)t1[i]=mul(t1[i-1],P{-1,1});
 for(int S=1;S<N;S++){int low=S&-S,R=S^low;int sz=__builtin_popcount(S);
  for(int T=(R-1)&R;R;T=(T-1)&R){int B=T|low;if(con[B]){int C=S^B;for(int m=1;m<sz;m++)if(F[C][m].size())add(F[S][m+1],mul(mu[B],F[C][m]));}if(!T)break;}
  if(con[S]){if(sz==1)mu[S]={1};else{P r(sz,0);for(int m=2;m<=sz;m++)if(F[S][m].size())add(r,mul(F[S][m],P(m,1)),-1);mu[S]=r;}F[S][1]=mu[S];
   P f(sz,0);for(int U=(S-1)&S;;U=(U-1)&S){add(f,mul(t1[sz-__builtin_popcount(U)-1],h[U]));if(!U)break;}h[S]=f;}
  else{int c=low,p=0;while(c!=p){p=c;for(int i=0;i<n;i++)if(c>>i&1)c|=adj[i]&S;}h[S]=mul(h[c],h[S^c]);}
 }
 P a=mu[N-1];if((n-1)&1)for(auto&x:a)x=-x;P d=a;add(d,h[N-1],-1);
 cnt++;bool neg=0,u=1,l=1;for(ll x:d)if(x<0)neg=1;for(int i=0;i+1<=(n-1)/2;i++)if(d[i]>d[i+1])u=0;for(int i=1;i+1<n;i++)if((__int128)d[i]*d[i]<(__int128)d[i-1]*d[i+1])l=0;
 // gamma
 P g=a;bool gp=1;for(int i=0;2*i<=n-1;i++){ll c=g[i];if(c<0)gp=0;P b={1};for(int j=0;j<n-1-2*i;j++)b=mul(b,P{1,1});for(size_t j=0;j<b.size();j++)g[i+j]-=c*b[j];}
 bneg+=neg;bu+=!u;bl+=!l;bg+=!gp;
 if(neg||!u||!l||!gp||getenv("ALL")){printf("%s mu",s.c_str());for(ll x:a)printf(" %lld",x);printf(" h");for(ll x:h[N-1])printf(" %lld",x);printf(" %d%d%d%d\n",!neg,u,l,gp);}
 }
 printf("count %lld neg %lld nonunim %lld nonlc %lld nongamma %lld\n",cnt,bneg,bu,bl,bg);}
