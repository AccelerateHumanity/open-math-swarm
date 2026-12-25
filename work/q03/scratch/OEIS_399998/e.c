/* E(n) = n - S(a(n)), S(K)=sum_{k<=K} a(k)^2 ; block statistics, then the S-extrapolation */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int c,char**v){long N=atol(v[1]);uint16_t*a=malloc(2*(N+2));a[0]=0;long nextp=16;
static long S[70000];S[0]=0;for(int i=1;i<70000;i++)S[i]=-1;
double lo=9,hi=0,elo=9,ehi=-9;long win0=0,osc=0;
for(long n=0;n<N;n++){long i=a[n];if(i>n){printf("fail inner %ld\n",n);return 0;}long q=a[i];long j=n-q*q;if(j<0){printf("fail %ld\n",n);return 0;}
long x=a[j]+1;if(x>=65535){printf("overflow\n");return 1;}a[n+1]=x;
if(S[x]<0)S[x]=S[x-1]+(long)a[x]*a[x];
long m=n+1;double R=(double)x*x/m,e=(double)(m-S[x])/m;
if(R>1.30)win0=m;long df=labs((long)a[m]-(long)a[n]);if(df>osc)osc=df;
if(R<lo)lo=R;if(R>hi)hi=R;if(e<elo)elo=e;if(e>ehi)ehi=e;
if(m==nextp||m==N){printf("to n=%ld: R=a^2/n in [%.5f,%.5f]  E/n in [%.6f,%.6f] max|a(n)-a(n-1)|=%ld\n",m,lo,hi,elo,ehi,osc);lo=9;hi=0;elo=9;ehi=-9;osc=0;nextp*=2;}}
printf("last n with R>1.30: %ld\n",win0);
double s=0;double nk=1000;
for(long k=1;k<=N;k++){s+=(double)a[k]*a[k];if(k>=nk||k==N){printf("K=%ld  n=S(K)=%.4e  K^2/S=%.5f\n",k,s,(double)k*k/s);nk*=1.8;}}
return 0;}
