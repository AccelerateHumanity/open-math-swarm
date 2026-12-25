#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  long N=atol(argv[1]);
  uint32_t *phi=malloc((N+1)*sizeof(uint32_t));
  for(long i=0;i<=N;i++)phi[i]=i;
  for(long p=2;p<=N;p++) if(phi[p]==p) for(long m=p;m<=N;m+=p) phi[m]-=phi[m]/p;
  uint32_t *t=malloc(sizeof(uint32_t)*(N/5+1000)); long L=0,pc=0,bad=0;
  for(long n=1;n<=N;n++){
    uint32_t v=phi[n]; long lo=0,hi=L;
    while(lo<hi){long mid=(lo+hi)/2; if(t[mid]<v)lo=mid+1; else hi=mid;}
    t[lo]=v; if(lo==L)L++;
    if(n>=2 && v==n-1)pc++;
    if(n>=2 && L!=pc){ if(!bad) printf("first mismatch n=%ld L=%ld pi=%ld\n",n,L,pc); bad++;}
  }
  printf("N=%ld L=%ld pi=%ld mismatches=%ld\n",N,L,pc,bad);
}
