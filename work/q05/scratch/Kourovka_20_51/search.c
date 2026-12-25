// For each prime t in [5,X], find the least odd r>=3 such that N=1+r(t-r) is
// "r-admissible": for every prime p | N, ord_r(p) divides v_p(N).
// Then the Frobenius group V x| C_r (V = sum of F_{p^{ord}} copies, C_r acting by a primitive r-th root)
// has odd order r*N, is non-abelian, and has r+(N-1)/r = t classes.
// Test is sufficient-only: trial division by primes < B, cofactor must be 1, a prime, or a prime square.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 a=sp[i];u64 x=powm(a,d,n);if(x==1||x==n-1)continue;int ok=0;
  for(int j=1;j<s;j++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}} if(!ok)return 0;} return 1;}
static int ordr(u64 p,u64 r){u64 x=p%r,y=x;int k=1;while(y!=1){y=y*x%r;k++; if(k>100000)return -1;}return k;}
#define B 400
static int sp[200]; static int nsp=0;
static int admissible(u64 N,u64 r){
 for(int i=0;i<nsp;i++){u64 p=sp[i]; if((u64)p*p>N)break; if(N%p==0){int e=0;while(N%p==0){N/=p;e++;} if(e%ordr(p,r))return 0;}}
 if(N==1)return 1;
 if(isprime(N)) return ordr(N%r==0?0:N,r)==1 || (N%r==1);
 u64 s=(u64)sqrtl((long double)N); while(s*s>N)s--; while((s+1)*(s+1)<=N)s++;
 if(s*s==N && isprime(s)){ int o=ordr(s,r); return o==1||o==2; }
 return 0; }
int main(int argc,char**argv){
 u64 X=strtoull(argv[1],0,10);
 for(int p=2;p<B;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0)q=0;if(q)sp[nsp++]=p;}
 // sieve primes up to X
 char*c=calloc(X+1,1); for(u64 i=2;i*i<=X;i++)if(!c[i])for(u64 j=i*i;j<=X;j+=i)c[j]=1;
 u64 cnt=0,maxr=0,maxt=0; u64 hist[200]={0};
 for(u64 t=5;t<=X;t+=2){ if(c[t])continue; cnt++;
  u64 r; int found=0;
  for(r=3;r<t;r+=2){ u64 N=1+r*(t-r); if(admissible(N,r)){found=1;break;} }
  if(!found){printf("FAIL t=%llu\n",t);continue;}
  if(r<400)hist[r/2]++; if(r>maxr){maxr=r;maxt=t;printf("newmax r=%llu t=%llu N=%llu\n",r,t,1+r*(t-r));fflush(stdout);} }
 printf("primes checked %llu, max r %llu at t=%llu\n",cnt,maxr,maxt);
 for(int i=1;i<200;i++)if(hist[i])printf("r=%d: %llu\n",2*i+1,hist[i]);
}
