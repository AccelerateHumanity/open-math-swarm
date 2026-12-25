// A354971 with a ring buffer: reports every run of length >=4 up to N
#include <stdio.h>
#include <stdlib.h>
#define M (1u<<20)
static unsigned a[M],k[M];
int main(int c,char**v){unsigned long N=strtoul(v[1],0,10),n,cnt[12]={0},r=1,next=1000000000;
a[1]=1;a[2]=0;k[1]=1;k[0]=1;unsigned cur=0,mx=1;
for(n=2;n<N;n++){unsigned t=k[a[(n-cur)&(M-1)]];if(t>=M-1){puts("overflow");return 1;}
 if(t>mx)mx=t;k[t]++;a[(n+1)&(M-1)]=t;
 if(t==cur)r++;else{cnt[r>11?11:r]++;if(r>=4)printf("run %lu value %u positions %lu..%lu\n",r,cur,n-r+1,n);r=1;}
 cur=t;
 if(n+1==next||n+1==N){printf("n=%lu max=%u current run=%lu runs:",n+1,mx,r);for(int i=1;i<12;i++)printf(" %lu",cnt[i]);puts("");fflush(stdout);next+=1000000000;}}}
