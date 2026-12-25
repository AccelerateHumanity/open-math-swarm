#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c,char**v){long N=atol(v[1]);int*a=malloc(4*(N+2));a[0]=0;long nextp=16;
long fe=0;double lo=9,hi=0;long minv=1<<30,maxv=0;
for(long n=0;n<N;n++){long i=a[n];if(i>n){printf("fail inner %ld\n",n);return 0;}long q=a[i];long j=n-q*q;if(j<0){printf("fail %ld\n",n);return 0;}a[n+1]=a[j]+1;
double r=a[n+1]/sqrt(n+1);if(r<lo)lo=r;if(r>hi)hi=r;
if(n+1==nextp){printf("n=%ld a=%d r=%.5f; block lo %.5f hi %.5f\n",n+1,a[n+1],r,lo,hi);lo=9;hi=0;nextp*=2;}}
for(int i=0;i<200;i++)printf("%d ",a[i]);puts("");}
