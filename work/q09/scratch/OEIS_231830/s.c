#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 f(u64 x,u64 m){ u128 x2=(u128)x*x%m; return (u64)(((u128)((x+m-1)%m)*x2+1)%m);}
int main(int c,char**v){ u64 N=atoll(v[1]); char*s=calloc(N+1,1); long hits=0;
 for(u64 i=2;i*i<=N;i++) if(!s[i]) for(u64 j=i*i;j<=N;j+=i) s[j]=1;
 for(u64 p=5;p<=N;p+=4){ if(s[p]) continue;
  // Brent cycle detection, stop if hit 0
  u64 x=5%p, n=1, power=1, lam=1, t=x; int found=0;
  if(x==0){found=1;}
  while(!found){ if(power==lam){t=x;power*=2;lam=0;} x=f(x,p); n++; lam++; if(x==0){found=1;break;} if(x==t) break; }
  if(found){ hits++; if(p<2000) printf("div p=%llu n=%llu\n",p,n); u128 m=(u128)p*p; u64 y=5%(u64)m; for(u64 k=1;k<n;k++) y=f(y,(u64)m);
    if(y%p) {printf("BUG p=%llu\n",p);} if(y==0) printf("SQUARE p=%llu n=%llu\n",p,n); }
 }
 printf("done N=%llu primes dividing some term: %ld\n",N,hits); }
