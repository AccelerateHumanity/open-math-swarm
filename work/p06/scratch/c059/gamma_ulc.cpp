// Conj 5.7 of 2611.35499: hill-climb over preorders on [n] minimising the ULC slack of gamma_k
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937 rng;
int n,q; double C[20][20];
bool match(const U*adj,U S,U T){ // Hall via DP is slow; Kuhn
  int m[16]; memset(m,-1,sizeof m);
  function<bool(int,U&)> go=[&](int u,U&vis){U c=adj[u]&T&~vis;while(c){int v=__builtin_ctz(c);vis|=1u<<v;if(m[v]<0||go(m[v],vis)){m[v]=u;return true;}c=adj[u]&T&~vis;}return false;};
  for(U s=S;s;s&=s-1){U vis=0;if(!go(__builtin_ctz(s),vis))return false;}return true;}
vector<double> gam(const U*adj){
  // reach set of matched T for each S by DP: family[S]=bitset of T matched
  vector<double> g(q+1,0); int N=1<<n; static vector<vector<char>> fam; fam.assign(N,{});
  fam[0].assign(N,0);fam[0][0]=1;
  // process S by adding lowest element: F[S]= {T u v: T in F[S\low], v in adj[low]\T}
  function<void(int,U,vector<U>&)> rec=[&](int i,U S,vector<U>&L){
    if(i==n){int k=__builtin_popcount(S);for(U T:L)if(!(T&S))g[k]++;return;}
    rec(i+1,S,L);
    if(__builtin_popcount(S)<q){static thread_local vector<int> seen;vector<U> M;vector<char> mk(N,0);
      for(U T:L){U c=adj[i]&~T&~S&~(1u<<i);while(c){U b=c&-c;c^=b;if(!mk[T|b]){mk[T|b]=1;M.push_back(T|b);}}}
      if(M.size())rec(i+1,S|1u<<i,M);}
  };
  vector<U> L={0};rec(0,0,L);return g;}
double slack(const vector<double>&g){double b=1e9;for(int k=1;k<q;k++){if(g[k+1]==0)continue;double a=g[k]/C[q][k];b=min(b,a*a/((g[k-1]/C[q][k-1])*(g[k+1]/C[q][k+1])));}return b;}
void close(U*a){for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(a[i]>>k&1)a[i]|=a[k];}
int main(int c,char**v){n=atoi(v[1]);double secs=atof(v[2]);rng.seed(atoi(v[3]));q=n/2;for(int i=0;i<20;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 auto t0=clock();double best=1e9;map<long,int> hist;long it=0,eqs=0;
 while((clock()-t0)/1e6<secs){U a[16];double p=(rng()%100)/250.0;for(int i=0;i<n;i++){a[i]=1u<<i;for(int j=0;j<n;j++)if(rng()%1000<p*1000)a[i]|=1u<<j;}
  if(rng()%2)for(int i=0;i<n;i++)a[i]&=~((1u<<i)-1);close(a);auto g=gam(a);double s=slack(g);int stale=0;
  while(stale<60&&(clock()-t0)/1e6<secs){U b[16];memcpy(b,a,sizeof a);int m=1+rng()%2;while(m--){int i=rng()%n,j=rng()%n;if(i!=j)b[i]^=1u<<j;}close(b);auto h=gam(b);double r=slack(h);it++;
    if(r<=s){if(r<s)stale=0;else stale++;s=r;memcpy(a,b,sizeof a);g=h;}else stale++;
    if(r<best-1e-12){best=r;printf("n=%d ratio %.9f g=",n,r);for(double x:h)printf("%.0f ",x);puts("");fflush(stdout);}
    if(r<1-1e-9){printf("COUNTEREXAMPLE ");for(int i=0;i<n;i++)printf("%x ",b[i]);puts("");return 0;}}
 }printf("n=%d done it=%ld best %.9f\n",n,it,best);}
