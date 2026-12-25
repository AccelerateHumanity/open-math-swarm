// For each prime t in [lo,hi] (t>=5), certify that t = k(G) for a non-abelian group G of odd order, via
// Family F(r):  Frobenius V x| C_r, k = r + (N-1)/r, N = 1+r(t-r) must be r-admissible.
// Family T(x1,x2,x3): (V1+V2+V3) x| C_3^2, V_i of order B_i=1+3x_i, kernels distinct subgroups of order 3,
//    k = 9 + 3e1 + e2 + 3e3 (e_j elementary symmetric in x1,x2,x3); each B_i must be odd and 3-admissible.
// Admissibility test is sufficient-only (trial division + cofactor prime/prime square).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
static int sp[200]; static int nsp=0;
static int admissible(u64 N,u64 r){
 for(int i=0;i<nsp;i++){u64 p=sp[i]; if((u64)p*p>N)break; if(N%p==0){int e=0;while(N%p==0){N/=p;e++;} int o=ordr(p,r); if(o<0||e%o)return 0;}}
 if(N==1)return 1;
 if(isprime(N)) return N%r==1;
 u64 s=(u64)sqrtl((long double)N); while(s*s>N)s--; while((s+1)*(s+1)<=N)s++;
 if(s*s==N && isprime(s)){ int o=ordr(s,r); return o==1||o==2; }
 return 0; }
static u64 L[64]; static int nL=0;
int main(int argc,char**argv){
 u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int R=atoi(argv[3]);
 for(int p=2;p<400;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0)q=0;if(q)sp[nsp++]=p;}
 for(u64 B=7;nL<40;B+=6) if(admissible(B,3)) L[nL++]=(B-1)/3;
 u64 sq=(u64)sqrtl((long double)hi)+2; char*bc=calloc(sq+1,1); for(u64 i=2;i*i<=sq;i++)if(!bc[i])for(u64 j=i*i;j<=sq;j+=i)bc[j]=1;
 const u64 SEG=10000000ULL; char*seg=malloc(SEG);
 u64 cnt=0,nF=0,nT=0,maxr=0,maxt=0; if(lo<5)lo=5;
 for(u64 s0=lo;s0<=hi;s0+=SEG){ u64 s1=s0+SEG-1; if(s1>hi)s1=hi; memset(seg,0,SEG);
  for(u64 p=2;p*p<=s1;p++) if(!bc[p]){ u64 st=(s0+p-1)/p*p; if(st<p*p)st=p*p; for(u64 j=st;j<=s1;j+=p)seg[j-s0]=1; }
  for(u64 t=s0|1;t<=s1;t+=2){ if(seg[t-s0])continue; cnt++; int ok=0;
   for(u64 r=3;r<=(u64)R && r<t;r+=2){ if(admissible(1+r*(t-r),r)){ok=1;nF++; if(r>maxr){maxr=r;maxt=t;} break;} }
   if(ok)continue;
   for(int i=0;i<nL&&!ok;i++)for(int j=i;j<nL&&!ok;j++){ u64 a=L[i],b=L[j];
     u64 al=(a+3)*(b+3), be=3+a+b+3*a*b; if(t<=al)continue; if((t-al)%be)continue; u64 x=(t-al)/be; if(x&1)continue;
     if(admissible(1+3*x,3)){ok=1;nT++;} }
   if(!ok){printf("UNCOVERED t=%llu\n",t);fflush(stdout);} }
 }
 printf("range [%llu,%llu]: primes %llu, Frobenius(r<=%d) %llu, C3^2-family %llu, max r used %llu at t=%llu\n",lo,hi,cnt,R,nF,nT,maxr,maxt);
}
