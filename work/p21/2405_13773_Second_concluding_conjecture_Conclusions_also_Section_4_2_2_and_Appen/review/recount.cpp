// Independent exhaustive recount of labelled spanning {0,1/m} vertices of P_CM(n,t).
// Usage: recount n t m. Support described by in-neighbour masks. Rank mod p=2^31-1 is exact here:
// minors are bounded (Hadamard) by about 4^15 < p for the supports that occur (<=15 arcs).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef long long ll; const ll P=2147483647;
int n,t,m,in_[8]; ll nv=0,bad=0,badno2=0; int maxarcs=0;
ll pw(ll a,ll e){ll r=1;for(a%=P;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
struct Basis{int N,rk;ll b[32][32];bool has[32];void init(int k){N=k;rk=0;fill(has,has+32,false);}
 void add(vector<ll>v){for(int c=0;c<N;c++){v[c]=(v[c]%P+P)%P;if(!v[c])continue;
  if(has[c]){ll f=v[c];for(int k=c;k<N;k++)v[k]=((v[k]-f*b[c][k])%P+P)%P;}
  else{ll i=pw(v[c],P-2);for(int k=c;k<N;k++)b[c][k]=v[k]*i%P;for(int k=0;k<c;k++)b[c][k]=0;has[c]=1;rk++;return;}}}};
void test(){
 int out[8]={0};for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1)out[u]++;
 if(!out[0])return;
 for(int v=t;v<n;v++){int d=__builtin_popcount(in_[v]);if(2*d>out[v]||d+out[v]==0)return;}
 int tight[128],nt=0;
 for(int W=2;W<1<<n;W+=2)if(W&((1<<t)-1)){int s=0;for(int v=1;v<n;v++)if(W>>v&1)s+=__builtin_popcount(in_[v]&~W);
  if(s<m)return;if(s==m)tight[nt++]=W;}
 int U[64],V[64],N=0;for(int v=1;v<n;v++)for(int u=0;u<n;u++)if(in_[v]>>u&1){U[N]=u;V[N]=v;N++;}
 if(N>30){puts("too many arcs");exit(1);}
 Basis B;B.init(N);vector<ll>r(N);
 for(int v=1;v<n;v++)if(__builtin_popcount(in_[v])==m){for(int a=0;a<N;a++)r[a]=V[a]==v;B.add(r);}
 for(int v=t;v<n;v++)if(2*__builtin_popcount(in_[v])==out[v]){for(int a=0;a<N;a++)r[a]=2*(V[a]==v)-(U[a]==v);B.add(r);}
 for(int i=0;i<nt&&B.rk<N;i++){int W=tight[i];for(int a=0;a<N;a++)r[a]=(W>>V[a]&1)&&!(W>>U[a]&1);B.add(r);}
 // for m=2 a 2-cycle gives x_ij+x_ji=1, not a P_CM constraint: deliberately not used
 if(B.rk<N)return; nv++;maxarcs=max(maxarcs,N);bool b=false,c2=false;
 for(int v=t;v<n;v++)b|=__builtin_popcount(in_[v])!=1;
 for(int a=0;a<N;a++)c2|=U[a]&&(in_[U[a]]>>V[a]&1);
 if(b){bad++;if(!c2)badno2++;}}
void rec(int v){if(v==n){test();return;}
 for(int M=0;M<1<<n;M++){if(M>>v&1)continue;int d=__builtin_popcount(M);if(v<t?d!=m:d>m)continue;in_[v]=M;rec(v+1);}}
int main(int c,char**a){n=atoi(a[1]);t=atoi(a[2]);m=atoi(a[3]);rec(1);
 printf("n=%d t=%d m=%d vertices=%lld violating=%lld violating_without_2cycle=%lld maxarcs=%d\n",n,t,m,nv,bad,badno2,maxarcs);fflush(stdout);}
