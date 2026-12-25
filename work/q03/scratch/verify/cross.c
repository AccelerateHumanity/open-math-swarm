#include <stdio.h>
#include <stdint.h>
static uint32_t a[4000000];
int main(){double s=0;int last=0;for(int n=0;n<3999999;n++){long q=a[a[n]];a[n+1]=a[n-q*q]+1;}
long ts[]={29000000000L,920000000000L,94000000000000L,0};int i=0;
for(int k=1;k<4000000;k++){s+=(double)a[k]*a[k];double r=(double)k*k/s;
 if(ts[i]&&s>=ts[i]){printf("n=%.3g R=%.5f\n",s,r);i++;}
 if(k>300000&&r>1.41421356&&!last){last=1;printf("K^2/S crosses sqrt2 at K=%d n=%.4g\n",k,s);}
 if(k>300000&&r<1.41421356&&last){last=0;printf(" back below at %.4g\n",s);}}}
