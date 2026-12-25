#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long L;
int main(){L N=1300000000;unsigned short*a=malloc((N+1)*2);a[0]=0;static L S[70000];double mx=0,mn=9,me=0,wk=0;L s=0;
for(L n=0;n<N;n++){L c=a[n];if(c>n){puts("fail");return 1;}L q=a[c];q*=q;if(q>n){puts("fail");return 1;}L v=a[n-q]+1;if(v>65535){puts("ovf");return 1;}a[n+1]=v;s+=v*v;if(n+1<70000)S[n+1]=s;if(n+1==3578272)printf("S(X0)=%lld\n",s);
double m=n+1,R=(double)v*v/m;if(n+1>1024){if(R<mn)mn=R;if(R>wk)wk=R;}if(n+1>=3578272&&R>mx)mx=R;if(n+1>1<<30){double e=fabs((m-S[v])/m);if(e>me)me=e;}}
printf("S(N)=%lld a(N)=%d R=%.5f\nmaxR from X0 %.6f; range n>1024: %.5f %.5f; max|E|/n above 2^30 %.6f\n",s,a[N],(double)a[N]*a[N]/N,mx,mn,wk,me);}
