// Rechecks certificate.txt by plain enumeration of all homomorphisms; exact
// 64-bit counts; determinant mod two primes (nonzero mod p => nonzero over Q).
// Input: cases; per case: n, #edges(G), edges, #H, then k, #edges(H), edges.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<int> V;
int n,k; bool A[16][16],HA[16][16]; int f[16],c[16]; unordered_map<ll,ll> cnt;
void rec(int v){ if(v==n){ int m[16]={0}; for(int h=0;h<k;h++) m[c[h]]++;
   ll key=0; for(int s=n;s>=1;s--) key=key*13+m[s]; cnt[key]++; return; }
  for(int h=0;h<k;h++){ bool ok=true; for(int u=0;u<=v&&ok;u++) if(A[u][v]&&!HA[u==v?h:f[u]][h]) ok=false;
    if(!ok) continue; f[v]=h; c[h]++; rec(v+1); c[h]--; } }
void parts(int r,int mx,V&m,vector<ll>&out){ if(!r){ll key=0; for(int s=n;s>=1;s--) key=key*13+m[s]; out.push_back(key);return;}
  for(int a=min(r,mx);a;a--){m[a]++;parts(r-a,a,m,out);m[a]--;} }
ll pw(ll b,ll e,ll p){ll r=1;b%=p;for(;e;e>>=1,b=b*b%p)if(e&1)r=r*b%p;return r;}
int main(){ int T;cin>>T; while(T--){ int e,q;cin>>n>>e; memset(A,0,sizeof A);
  while(e--){int a,b;cin>>a>>b;A[a][b]=A[b][a]=1;} cin>>q; V m(n+1); vector<ll> P; parts(n,n,m,P);
  vector<vector<ll>> M; int kmin=99,kmax=0; for(int i=0;i<q;i++){ cin>>k>>e; kmin=min(kmin,k);kmax=max(kmax,k); memset(HA,0,sizeof HA);
    while(e--){int a,b;cin>>a>>b;HA[a][b]=HA[b][a]=1;} cnt.clear(); memset(c,0,sizeof c); rec(0);
    vector<ll> r; for(ll x:P) r.push_back(cnt.count(x)?cnt[x]:0); M.push_back(r); }
  printf("n=%d partitions=%zu rows=%d |V(H)| %d..%d",n,P.size(),q,kmin,kmax);
  for(ll p:{1000000007LL,998244353LL}){ auto B=M; int rk=0; for(size_t j=0;j<P.size();j++){ int s=rk; while(s<q&&B[s][j]%p==0)s++; if(s==q)continue;
     swap(B[s],B[rk]); ll iv=pw(B[rk][j],p-2,p); for(int i=rk+1;i<q;i++){ ll t=B[i][j]%p*iv%p; if(t) for(size_t l=j;l<P.size();l++) B[i][l]=((B[i][l]-t*(B[rk][l]%p))%p+p)%p; } rk++; }
   printf(" rank mod %lld = %d",p,rk);} puts(""); fflush(stdout);} }
