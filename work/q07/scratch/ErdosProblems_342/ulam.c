// Ulam numbers <= N by bitsets: once = sums seen at least once, twice = at least twice.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
int main(int c,char**v){ long N=atol(v[1]); long W=N/64+3;
 u64*A=calloc(W,8),*o=calloc(W,8),*t=calloc(W,8); long*L=malloc(8*(N/4+100)); long n=0;
 long u=1;
 while(u<=N){
  // add sums u+a, a<u already in A
  long q=u>>6,r=u&63; long top=(u<N-u?u:N-u)/64+1; if(top+q+2>W) top=W-q-2;
  if(r) { u64 prev=0; u64*oo=o+q,*tt=t+q; 
    for(long i=0;i<=top;i++){u64 s=(A[i]<<r)|(i?A[i-1]>>(64-r):0); tt[i]|=oo[i]&s; oo[i]|=s;} }
  else for(long i=0;i<=top;i++){u64 s=A[i]; t[q+i]|=o[q+i]&s; o[q+i]|=s;}
  A[u>>6]|=1ULL<<(u&63); L[n++]=u;
  if(u==1){u=2;continue;}
  long m=u+1,w=m>>6; u64 x=(o[w]&~t[w])&(~0ULL<<(m&63));
  while(!x&&++w<W) x=o[w]&~t[w];
  if(w>=W)break; u=w*64+__builtin_ctzll(x);
 }
 printf("N=%ld count=%ld density=%f first:",N,n,(double)n/N); for(int i=0;i<14;i++)printf(" %ld",L[i]); puts("");
 #define IN(x) ((A[(x)>>6]>>((x)&63))&1)
 long p=0,last=0,x=1000; for(long i=0;i<n;i++){ if(L[i]>x||i==n-1){printf("  x=%ld count=%ld pairs(a,a+2)=%ld last=%ld\n",x,i,p,last);x*=10;} if(L[i]+2<=N&&IN(L[i]+2)){p++;last=L[i];}}
 long best=n,bp=0; for(long P=1;P<=n/2;P++){ long m=n-2-P; while(m>=0&&L[m+P+1]-L[m+P]==L[m+1]-L[m])m--; if(m<best){best=m;bp=P;}}
 printf("over periods p<=%ld: smallest last-mismatch index m=%ld (p=%ld) of %ld terms\n",n/2,best,bp,n);
}
