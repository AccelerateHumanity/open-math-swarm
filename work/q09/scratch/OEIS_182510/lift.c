#include <stdio.h>
int main(){long long A[3]={0,1,3},P=0,Q=1;long long T=6;int k=1;
for(long long n=2;n<=(3ll<<33)+2;n++){long long r=(Q^n)-P;P=Q;Q=r;
 if(n>=T&&n<=T+2){long long d=r-A[n-T];if(n==T)printf("k=%d e:",k);printf(" %lld%s",d>>k,(d&((1ll<<k)-1))?"(BAD)":"");if(n==T+2){printf("\n");T*=2;k++;}}}}
