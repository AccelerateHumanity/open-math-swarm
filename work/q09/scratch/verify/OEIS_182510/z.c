#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
/* independent: overflow-trapped iteration, zeros, max by decade, 2-adic lift at T_k, checkpoints */
int main(int c,char**v){int64_t N=atoll(v[1]);int64_t p=0,q=1,mx=1,r,at=1;long pos=0,neg=0;int64_t dec=10;
int k=1;int64_t T=6;int64_t b[3]={0,1,3};int bad=0,odd0=0;printf("zero 0\n");pos=1;
for(int64_t n=2;n<=N;n++){if(__builtin_sub_overflow(q^n,p,&r)){printf("OVERFLOW %ld\n",n);return 1;}
 p=q;q=r;
 if(r==0)printf("zero %ld\n",n);
 int64_t m=r<0?-r:r;if(m>mx){mx=m;at=n;}
 pos+=r>0;neg+=r<0;
 if(__builtin_expect(n>=T,0)){int64_t d=r-b[n-T];if(d&((1LL<<k)-1))bad++; if((d>>k)&1)odd0++;
   if(n==T+2){if(!odd0)printf("v zero at k=%d\n",k);odd0=0;k++;T*=2;}}
 if(n==dec){printf("n=%ld a=%ld max=%ld at %ld pos=%ld neg=%ld\n",n,r,mx,at,pos,neg);fflush(stdout);dec*=10;}
}
printf("end %ld max=%ld liftbad=%d kmax=%d\n",N,mx,bad,k-1);}
