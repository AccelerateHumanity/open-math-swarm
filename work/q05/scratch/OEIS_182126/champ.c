// Track most frequent value of a(n)=p_n p_{n+1} mod p_{n+2}, n=1..x, for primes up to LIMIT.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64;
#define MAXV 4000000
static u64 cnt[MAXV];
int main(int argc,char**argv){
  u64 LIMIT=strtoull(argv[1],0,10); u64 X0=strtoull(argv[2],0,10);
  u64 sq=(u64)sqrtl((long double)LIMIT)+2;
  char*small=calloc(sq+1,1); u64*sp=malloc(sizeof(u64)*(sq/2+10)); u64 ns=0;
  for(u64 i=2;i<=sq;i++) if(!small[i]){ if(i>2) sp[ns++]=i; for(u64 j=i*i;j<=sq;j+=i) small[j]=1;}
  const u64 SEG=1<<24; // odd numbers per segment
  char*seg=malloc(SEG);
  u64 p0=0,p1=0,p2=0; u64 n=0; // n = index of p2 (prime(n) = p2)
  u64 maxc=0, leader=0; u64 viol=0, nchange=0;
  u64 lastbad=0;
  // process prime 2
  #define FEED(P) do{ p0=p1;p1=p2;p2=(P); n++; if(n>=3){ u64 m=n-2; \
      unsigned __int128 pr=(unsigned __int128)p0*p1; u64 v=(u64)(pr%p2); \
      if(v>=MAXV){fprintf(stderr,"big v %llu\n",v);return 1;} \
      u64 c=++cnt[v]; \
      if(c>maxc){ maxc=c; if(v!=leader){ if(m>X0) {nchange++; printf("x=%llu new leader %llu count %llu p=%llu\n",m,v,c,p0);} leader=v;} } \
      if(c==maxc && m>X0 && v%120!=0){ viol++; if(viol<=50) printf("VIOLATION x=%llu v=%llu count=%llu leader=%llu\n",m,v,c,leader);} \
      if(m==X0){ printf("at x=X0=%llu leader=%llu count=%llu p=%llu\n",m,leader,maxc,p0);} \
    } }while(0)
  FEED(2);
  for(u64 lo=1; lo<=LIMIT; lo+=2*SEG){ // seg[i] represents lo+2i
    memset(seg,0,SEG);
    u64 hi=lo+2*SEG; // exclusive
    for(u64 k=0;k<ns;k++){ u64 p=sp[k]; u64 pp=p*p; if(pp>=hi) break;
      u64 s = pp>=lo? pp : ((lo+p-1)/p)*p; if(s%2==0) s+=p;
      for(u64 j=(s-lo)/2;j<SEG;j+=p) seg[j]=1; }
    if(lo==1) seg[0]=1;
    for(u64 i=0;i<SEG;i++) if(!seg[i]){ u64 q=lo+2*i; if(q>LIMIT) break; FEED(q);} 
  }
  printf("done: last x=%llu p=%llu leader=%llu count=%llu changes=%llu violations=%llu\n",n-2,p0,leader,maxc,nchange,viol);
  // top 15
  for(int t=0;t<15;t++){u64 bv=0,bc=0; for(u64 v=0;v<MAXV;v++) if(cnt[v]>bc){bc=cnt[v];bv=v;} printf("  %llu: %llu (mod120=%llu)\n",bv,bc,bv%120); cnt[bv]=0;}
  return 0;
}
