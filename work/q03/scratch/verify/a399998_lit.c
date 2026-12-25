#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long L;
int main(){L N=300000000;unsigned short*a=malloc((N+1)*2);a[0]=0;L K=40000;L*S=calloc(K+1,8);L bad=0,idbad=0;
for(L n=0;n<N;n++){L c=a[n];if(c>n){printf("fail %lld\n",n);return 1;}L q=a[c];q*=q;if(q>n){printf("fail %lld\n",n);return 1;}a[n+1]=a[n-q]+1;}
for(L k=1;k<=K;k++)S[k]=S[k-1]+(L)a[k]*a[k];
for(L n=1;n<N;n++){L f=(L)a[a[n]]*a[a[n]],g=(L)a[a[n+1]]*a[a[n+1]];if(n+1-S[a[n+1]]!=(n-f)-S[a[n-f]]+1+f-g)idbad++;}
printf("identity failures %lld\na(4e6)=%d S(1024)=%lld\n",idbad,a[4000000],S[1024]);
L lo=1;double mn=9,mx=0,me=0;for(L n=1;n<=N;n++){double R=(double)a[n]*a[n]/n,e=fabs((double)(n-S[a[n]])/n);if(R<mn)mn=R;if(R>mx)mx=R;if(e>me)me=e;if((n&(n-1))==0||n==N){printf("%lld %.5f %.5f %.6f\n",n,mn,mx,me);mn=9;mx=me=0;}}
double m=0;for(L n=3578272;n<=N;n++){double R=(double)a[n]*a[n]/n;if(R>m)m=R;}printf("max R from X0 %.6f\n",m);
L s=0;for(L k=1;k<=N;k++){s+=(L)a[k]*a[k];if(k==3578272||k%30000000==0)printf("pred K=%lld n=%.4e R=%.5f\n",k,(double)s,(double)k*k/s);}}
