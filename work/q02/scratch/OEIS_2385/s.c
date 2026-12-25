#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){if(n<2)return 0;u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=pw(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 rev(u64 n){u64 r=0;while(n){r=r*10+n%10;n/=10;}return r;}
static int ispal(u64 n){return rev(n)==n;}
int main(int argc,char**argv){
 u64 N=strtoull(argv[1],0,10); /* sieve [0,N) */
 /* palindromes (all) < N, sorted */
 u64 cap=4000000; u64*P=malloc(cap*8); u64 np=0;
 for(u64 x=2;x<10&&x<N;x++)P[np++]=x; if(11<N)P[np++]=11;
 /* odd-digit palindromes len 3,5,... generated in increasing order */
 for(int L=3;;L+=2){u64 lo=1;for(int i=0;i<L/2;i++)lo*=10; /* half = first (L+1)/2 digits */
  u64 hs=lo, he=lo*10; int stop=0; u64 t; 
  for(u64 h=hs;h<he;h++){u64 v=h; u64 q=h/10; while(q){v=v*10+q%10;q/=10;} if(v>=N){stop=1;break;} if(np>=cap){cap*=2;P=realloc(P,cap*8);} P[np++]=v;}
  if(stop)break; }
 fprintf(stderr,"%llu palindromes\n",np);
 u64 S=1; while(S*S<N)S++; S++;
 char*sm=calloc(S+1,1); for(u64 i=2;i<=S;i++)sm[i]=1; for(u64 i=2;i*i<=S;i++)if(sm[i])for(u64 j=i*i;j<=S;j+=i)sm[j]=0;
 u64*pr=malloc(S*8);u64 npr=0;for(u64 i=3;i<=S;i++)if(sm[i])pr[npr++]=i;
 u64*nx=malloc(npr*8);
 const u64 SEG=1<<19; /* odd numbers per segment */
 unsigned char*seg=malloc(SEG);
 u64 count=1; /* prime 2 counted */ u64 pi=0; u64 found=0, palpr=0;
 /* handle P with value 2 */
 for(u64 k=0;k<npr;k++){u64 p=pr[k];u64 s=p*p; nx[k]=(s-1)/2;} /* index of odd: n=2i+1 */
 u64 total=(N)/2; /* odd n=2i+1 < N, i in [0,total) */
 u64 cur=0; /* palindrome pointer */
 if(np&&P[0]==2){ palpr++; /* pi(2)=1 not prime */ cur=1;}
 for(u64 base=0;base<total;base+=SEG){
  u64 len=SEG; if(base+len>total)len=total-base;
  memset(seg,1,len); if(base==0)seg[0]=0; /* 1 */
  for(u64 k=0;k<npr;k++){u64 p=pr[k];u64 j=nx[k]; if(j>=base+len){continue;} j-=base; for(;j<len;j+=p)seg[j]=0; nx[k]=j+base;}
  u64 endval=2*(base+len)+1; /* numbers < endval */
  if(cur<np && P[cur]<endval){
    u64 c=count; u64 idx=0;
    while(cur<np && P[cur]<endval){ u64 v=P[cur]; if(v%2==0){cur++;continue;} u64 i=(v-1)/2-base; for(;idx<=i;idx++)c+=seg[idx];
      if(seg[i]){palpr++; u64 ip=c; if(ispal(ip)&&isprime(ip)){found++;printf("p=%llu pi=%llu\n",v,ip);fflush(stdout);} }
      cur++; }
  }
  u64 s=0; for(u64 i=0;i<len;i++)s+=seg[i]; count+=s;
 }
 printf("N=%llu pi(N)=%llu palprimes=%llu found=%llu\n",N,count,palpr,found);
}
