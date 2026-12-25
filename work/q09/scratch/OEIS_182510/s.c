#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long long N=atoll(v[1]),p=0,q=1;long long z=1,pos=1,neg=0,mx=0;printf("zero 0\n");
for(long long n=2;n<=N;n++){long long r=(q^n)-p;p=q;q=r;if(r==0){z++;printf("zero %lld (#%lld)\n",n,z);}if(r>0)pos++;if(r<0)neg++;long long s=llabs(r);if(s>mx)mx=s;
if((n&(n-1))==0||n%(N/8)==0)printf("n=%lld z=%lld pos=%lld neg=%lld max=%lld a=%lld,%lld\n",n,z,pos,neg,mx,p,q);}}
