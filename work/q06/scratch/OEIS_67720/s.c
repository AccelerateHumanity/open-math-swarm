#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=(u128)r*a%m;a=(u128)a*a%m;e>>=1;}return r;}
int main(int argc,char**argv){
  u64 N=atoll(argv[1]); u64 S=1<<20;
  char*comp=calloc(N+2,1); for(u64 i=2;i*i<=N+1;i++) if(!comp[i]) for(u64 j=i*i;j<=N+1;j+=i) comp[j]=1;
  u64 np=0; for(u64 i=2;i<=N+1;i++) if(!comp[i]) np++;
  u64 *P=malloc(np*8),*R=malloc(np*8); u64 m=0;
  for(u64 p=5;p<=N+1;p++) if(!comp[p]&&p%4==1){ u64 c=2,r; for(;;c++){ if(pw(c,(p-1)/2,p)==p-1) break;} r=pw(c,(p-1)/4,p); P[m]=p;R[m]=r;m++; }
  /* totient of k+1 needs factor sieve: compute phi(k+1) per segment via primes */
  u64 *pl=malloc(np*8); u64 q=0; for(u64 i=2;i<=N+1;i++) if(!comp[i]) pl[q++]=i;
  u64 *rem=malloc(S*8),*ph=malloc(S*8),*rem2=malloc(S*8),*ph2=malloc(S*8);
  u64 cnt=0;
  for(u64 lo=1;lo<=N;lo+=S){ u64 hi=lo+S; if(hi>N+1) hi=N+1; u64 L=hi-lo;
    for(u64 i=0;i<L;i++){u64 k=lo+i; rem[i]=ph[i]=k*k+1; rem2[i]=ph2[i]=k+1;}
    for(u64 i=0;i<L;i++){u64 k=lo+i; if(k&1){rem[i]/=2; ph[i]/=2;}}
    for(u64 t=0;t<m;t++){u64 p=P[t]; if(p*p>(hi-1)*(hi-1)+1) break; for(int s=0;s<2;s++){u64 r=s?p-R[t]:R[t]; u64 st=(r+p-(lo%p))%p; for(u64 i=st;i<L;i+=p){ ph[i]-=ph[i]/p; while(rem[i]%p==0) rem[i]/=p; }}}
    for(u64 i=0;i<L;i++) if(rem[i]>1) ph[i]-=ph[i]/rem[i];
    for(u64 t=0;t<q;t++){u64 p=pl[t]; if(p*p>hi) break; u64 st=(p-((lo+1)%p))%p; for(u64 i=st;i<L;i+=p){ ph2[i]-=ph2[i]/p; while(rem2[i]%p==0) rem2[i]/=p; }}
    for(u64 i=0;i<L;i++) if(rem2[i]>1) ph2[i]-=ph2[i]/rem2[i];
    for(u64 i=0;i<L;i++){u64 k=lo+i; if((u128)k*ph2[i]==ph[i]){ cnt++; if(ph2[i]!=k) printf("EXCEPTION k=%llu\n",k);} }
  }
  printf("N=%llu members=%llu\n",N,cnt); return 0;}
