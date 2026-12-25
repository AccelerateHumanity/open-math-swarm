#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u;
// odd-only segmented sieve; tracks S(x)=#odious-#evil primes<=x; min per dyadic block; also S0 with zeros counted
int main(int c,char**v){u N=strtoull(v[1],0,10);u L=1<<19; // odds per segment
 u r=sqrt((double)N)+2;char*b=calloc(r+1,1);unsigned*p=malloc(4*(r/2+10));u*nx=malloc(8*(r/2+10));int k=0;
 for(u i=3;i<=r;i+=2)if(!b[i]){p[k]=i;nx[k++]=(i*i)/2;for(u j=i*i;j<=r;j+=2*i)b[j]=1;}
 char*s=malloc(L);long long S=1,T=-1+0,n=1;/*prime 2: '10': one 1, one 0*/ T=1;
 long long mn=1e18,mT=1e18;u at=0;int lev=1;double mr=1e9;
 for(u lo=0;2*lo<N;lo+=L){memset(s,0,L);u hi=lo+L;
  for(int i=0;i<k&&(u)p[i]*p[i]<2*hi;i++){u j=nx[i]-lo;unsigned q=p[i];for(;j<L;j+=q)s[j]=1;nx[i]=j+lo;}
  if(!lo)s[0]=1;
  for(u j=0;j<L;j++)if(!s[j]){u x=2*(lo+j)+1;int l=63-__builtin_clzll(x);
   if(l!=lev){printf("<2^%d n=%lld S=%lld min in block=%lld at %llu | zeros T=%lld min=%lld\n",lev+1,n,S,mn,at,T,mT);fflush(stdout);lev=l;mn=mT=1e18;}
   int w=__builtin_popcountll(x)&1;S+=w?1:-1;int z=(l+1-w)&1;T+=z?1:-1;n++;
   if(S<mn){mn=S;at=x;}if(T<mT)mT=T;
   if(S<0&&n>3){printf("NEG n=%lld p=%llu S=%lld\n",n,x,S);fflush(stdout);}
  }}
 printf("end N=%llu n=%lld S=%lld min=%lld at %llu\n",N,n,S,mn,at);}
