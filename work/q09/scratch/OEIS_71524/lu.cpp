// Leading principal minors mod p of [ i^(2^m)+j^(2^m) prime ], symmetric elimination with
// block pivots when a minor vanishes mod p. Reports every n whose minor is 0 mod p.
// Usage: lu m N p seed.  Only m=0,1,2 (sums < 2^64 needed: N<=50000 for m=2).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128;
u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=(u128)r*a%m;a=(u128)a*a%m;e>>=1;}return r;}
bool isp(u64 n){if(n<2)return 0;for(u64 q:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%q==0)return n==q;}
 u64 d=n-1;int s=0;while(d%2==0)d/=2,s++;for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=pw(a,d,n);if(x==1||x==n-1)continue;bool ok=0;for(int i=1;i<s&&!ok;i++){x=(u128)x*x%n;if(x==n-1)ok=1;}if(!ok)return 0;}return 1;}
int main(int c,char**v){int m=atoi(v[1]),N=atoi(v[2]);u64 p=strtoull(v[3],0,10); // p<2^31
 vector<vector<uint32_t>>A(N,vector<uint32_t>(N));
 for(int i=0;i<N;i++)for(int j=i;j<N;j++){u64 x=i+1,y=j+1;for(int k=0;k<m;k++)x*=x,y*=y;A[i][j]=A[j][i]=isp(x+y);}
 int k=0;while(k<N){int b=1; // smallest b with leading b x b block of the Schur complement invertible
  vector<vector<u64>>inv;
  for(;k+b<=N;b++){vector<vector<u64>>W(b,vector<u64>(2*b));for(int i=0;i<b;i++){for(int j=0;j<b;j++)W[i][j]=A[k+i][k+j];W[i][b+i]=1;}
   bool ok=1;for(int i=0;i<b&&ok;i++){int r=i;while(r<b&&!W[r][i])r++;if(r==b){ok=0;break;}swap(W[r],W[i]);u64 q=pw(W[i][i],p-2,p);for(auto&x:W[i])x=x*q%p;for(int t=0;t<b;t++)if(t!=i&&W[t][i]){u64 f=p-W[t][i];for(int j=0;j<2*b;j++)W[t][j]=(W[t][j]+f*W[i][j])%p;}}
   if(ok){inv.assign(b,vector<u64>(b));for(int i=0;i<b;i++)for(int j=0;j<b;j++)inv[i][j]=W[i][b+j];break;}
   printf("m=%d minor n=%d zero mod p\n",m,k+b);fflush(stdout);}
  if(k+b>N)break;
  #pragma omp parallel for schedule(dynamic,16)
  for(int i=k+b;i<N;i++){for(int s=0;s<b;s++){u64 f=0;for(int t=0;t<b;t++)f=(f+(u64)A[i][k+t]*inv[t][s])%p;if(!f)continue;f=p-f;
    uint32_t*a=A[i].data();const uint32_t*q=A[k+s].data();
    // p = 2^31-1 : Mersenne reduction
    for(int j=k+b;j<N;j++){u64 x=a[j]+f*q[j];x=(x&p)+(x>>31);x=(x&p)+(x>>31);a[j]=x>=p?x-p:x;}}}
  k+=b;}
 printf("m=%d done N=%d p=%llu\n",m,N,(unsigned long long)p);}
