#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){int64_t p=0,q=1,m=1;printf("0\n");
/* periods */
for(int k=1;k<=20;k++){uint64_t M=(1ull<<k)-1,x=0,y=1,n=1,T=3ull<<k;uint64_t c=0;do{uint64_t z=((y^(n+1))-x)&M;x=y;y=z;n++;c++;}while(!(x==0&&y==1&&((n-1)&M)==0));if(c!=T)printf("bad k %d %lu\n",k,c);}
/* least period of the value sequence alone */
for(int k=1;k<=14;k++){uint64_t M=(1ull<<k)-1,T=3ull<<k;uint64_t*A=malloc(16*T+64);A[0]=0;A[1]=1;for(uint64_t n=2;n<2*T;n++)A[n]=((A[n-1]^n)-A[n-2])&M;uint64_t ds[2]={T/2,T/3};for(int j=0;j<2;j++){int ok=1;for(uint64_t n=0;n<T;n++)if(A[n]!=A[n+ds[j]]){ok=0;break;}if(ok)printf("smaller period k=%d %lu\n",k,ds[j]);}for(uint64_t n=0;n<T;n++)if(A[n]!=A[n+T]){printf("not period %d\n",k);break;}free(A);}
for(int64_t n=2;n<=100000000000LL;n++){int64_t r=(q^n)-p;p=q;q=r;if(!r)printf("%ld\n",n);int64_t t=r<0?-r:r;if(t>m)m=t;}
printf("max %ld\n",m);}
