#include "crimw.h"
int main(int c,char**v){int N=atoi(v[1]); build(N); long bad0=0; 
 for(int n=2;n<=N;n++){ map<int,long> h; long ex=0,tot=0,ex1=0,cr=0; for(u m=0;m<(1ULL<<(n-2));m++){u w=(1ULL<<n)|(m<<1)|1; int k,L,R; score(w,k,L,R); int g=T[w]; h[g]++; tot++; bool z=(n%2==0)&&(min(k,L+R)%2==0); if(z!=(g==0)) bad0++; 
  if(n%2==0){ if(g!=0&&g!=2) ex++; } else { if(g==2) ex++; if((g==1)!=((L+R)%2==0)) ex1++; } }
  printf("n=%d tot=%ld ex=%ld ex1=%ld bad0=%ld |",n,tot,ex,ex1,bad0); for(auto&p:h) printf(" %d:%ld",p.first,p.second); puts(""); fflush(stdout);} }
