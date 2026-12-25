// PathFinder-style router for permutations of directed Q_n. Success is re-verified; failure is NOT a proof.
#define HG 0.05
#define PM 3.0
#include <bits/stdc++.h>
using namespace std; typedef vector<int> P; int n,N; mt19937 rng(1);
int maxit=6000;
bool route(const P&s,int&iters){
  vector<double> h(N*n,0); vector<int> occ(N*n,0); vector<vector<int>> path(N);
  double pf=0.5; vector<int> ord(N); iota(ord.begin(),ord.end(),0);
  for(int it=0;it<maxit;it++){ shuffle(ord.begin(),ord.end(),rng);
    for(int v:ord){ if(it){bool bad=false; for(int e:path[v]) if(occ[e]>1)bad=true; if(!bad)continue;}
      for(int e:path[v])occ[e]--; path[v].clear(); if(s[v]==v)continue;
      double d[128]; int pr[128]; bool dn[128]; for(int i=0;i<N;i++){d[i]=1e18;dn[i]=0;} d[v]=0;
      while(1){int b=-1; for(int i=0;i<N;i++) if(!dn[i]&&(b<0||d[i]<d[b]))b=i; if(b==s[v])break; dn[b]=1;
        for(int k=0;k<n;k++){int e=b*n+k,w=b^(1<<k); if(dn[w])continue;
          double c=(1+h[e])*(1+pf*occ[e])+1e-3*(rng()&255)/256.; if(d[b]+c<d[w]){d[w]=d[b]+c;pr[w]=e;}}}
      for(int w=s[v];w!=v;){int e=pr[w];path[v].push_back(e);occ[e]++;w=e/n;} }
    bool ok=true; for(int e=0;e<N*n;e++) if(occ[e]>1){ok=false;h[e]+=HG*(occ[e]-1);}
    pf=min(pf*1.02,PM);
    if(ok){ // independent verification
      vector<char> u(N*n,0); for(int v=0;v<N;v++){int x=v; for(int i=path[v].size()-1;i>=0;i--){int e=path[v][i]; if(e/n!=x||u[e])abort(); u[e]=1;x^=1<<(e%n);} if(x!=s[v])abort();}
      iters=it+1;return true;}
  } iters=maxit;return false;}
long tot=0,fail=0,sumit=0; 
bool test(const P&s,const char*tag){int it;tot++;bool ok=false;for(int r=0;r<4&&!ok;r++){ok=route(s,it);sumit+=it;}
  if(!ok){fail++;printf("H %s",tag);for(int x:s)printf(" %d",x);puts("");} return ok;}
int hard(const P&s){int t=0,it;for(int r=0;r<5;r++){route(s,it);t+=it;}return t;}
int main(int c,char**v){string m=v[1];n=atoi(v[2]);N=1<<n;long cnt=c>3?atol(v[3]):0; if(c>4)rng.seed(1);
  P s(N); iota(s.begin(),s.end(),0);
  if(m=="file"){ifstream f(v[4]);while(f>>s[0]){for(int i=1;i<N;i++)f>>s[i]; test(s,"file");fflush(stdout);}}
  if(m=="all"){do test(s,"all"); while(next_permutation(s.begin(),s.end()));}
  if(m=="rand")for(long i=0;i<cnt;i++){shuffle(s.begin(),s.end(),rng);test(s,"rand");}
  if(m=="near"){ // antipode composed with a permutation of random small support
    for(long i=0;i<cnt;i++){for(int x=0;x<N;x++)s[x]=N-1-x; int k=1+rng()%8;for(int j=0;j<k;j++){int a=rng()%N,b=(rng()&1)?a^(1<<(rng()%n)):rng()%N;swap(s[a],s[b]);}test(s,"near");}}
  if(m=="trans"){ // all antipode∘transposition, all antipode∘3-cycle containing 0
    for(int b=1;b<N;b++){for(int x=0;x<N;x++)s[x]=N-1-x;swap(s[0],s[b]);test(s,"tr");
      for(int d=1;d<N;d++)if(d!=b){P t=s;swap(t[b],t[d]);test(t,"3c");}}}
  if(m=="affine"){ vector<int> col(n); P perm(n); 
    function<void(int,vector<char>)> rec=[&](int i,vector<char> span){ if(i==n){
        // canonical under coordinate permutations: B[p(j)] = p(A[j])
        iota(perm.begin(),perm.end(),0); do{ vector<int> B(n); for(int j=0;j<n;j++){int y=0;for(int k=0;k<n;k++)if(col[j]>>k&1)y|=1<<perm[k];B[perm[j]]=y;} if(B<col)return;}while(next_permutation(perm.begin(),perm.end()));
        P L(N,0);for(int x=1;x<N;x++){int k=__builtin_ctz(x);L[x]=L[x&(x-1)]^col[k];}
        vector<char> seen(N,0);for(int t=0;t<N;t++)if(!seen[t]){for(int x=0;x<N;x++)seen[t^L[x]^x]=1; for(int x=0;x<N;x++)s[x]=L[x]^t; test(s,"aff");} return;}
      for(int y=1;y<N;y++)if(!span[y]){col[i]=y;auto sp=span;for(int z=0;z<N;z++)if(span[z])sp[z^y]=1;rec(i+1,sp);} };
    vector<char> sp(N,0);sp[0]=1;rec(0,sp);}
  if(m=="climb"){ for(long i=0;i<cnt;i++){shuffle(s.begin(),s.end(),rng); if(i&1)for(int x=0;x<N;x++)s[x]=N-1-x; int h=hard(s);
      for(int k=0;k<1500;k++){P t=s;int q=1+rng()%2;while(q--)swap(t[rng()%N],t[rng()%N]);int g=hard(t);if(g>=h){s=t;h=g;} if(h>=5*maxit)break;}
      printf("climb end hardness %d ",h);test(s,"climb");puts("");}}
  printf("DONE %s n=%d tested=%ld unresolved=%ld avgit=%.2f\n",v[1],n,tot,fail,double(sumit)/tot);}
