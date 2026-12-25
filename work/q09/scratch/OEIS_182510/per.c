#include <stdio.h>
#include <math.h>
// period of (n,a(n),a(n+1)) mod 2^k ; zero count mod 2^k in a period; residues of n mod 2^j (j<=6) at which a=0 mod 2^k; lift displacement over a period
int main(){for(int k=1;k<=18;k++){unsigned M=(1u<<k)-1;unsigned p=0,q=1;unsigned long long n=1,z=0,lim=1ull<<34,seen[3]={0};
do{n++;unsigned r=((q^(unsigned)n)-p)&M;p=q;q=r;if(!r){z++;seen[(n%192)/64]|=1ull<<(n%64);}}while(!((n&M)==1&&p==0&&q==1)&&n<lim);
int c=0;for(int i=0;i<3;i++)c+=__builtin_popcountll(seen[i]);
printf("k=%d period%s %llu =2^k*%.3f zeros %llu (expected %.1f) classes mod192 hit %d\n",k,n>=lim?">":"",n-1,(double)(n-1)/(M+1),z,(double)(n-1)/(M+1),c);fflush(stdout);}
// normalised growth: rms of |a|/n^1.5 over dyadic blocks, and small values |a|<n
long long P=0,Q=1;double s=0;long long sm=0;for(long long n=2;n<(1ll<<31);n++){long long r=(Q^n)-P;P=Q;Q=r;s+=(double)r*r/pow(n,3);if((r<0?-r:r)<n)sm++;if((r<0?-r:r)<=3&&n>100)printf("small a(%lld)=%lld\n",n,r);if(((n+1)&n)==0){printf("block to %lld rms %.4f  |a|<n: %lld\n",n+1,sqrt(s/((n+1)/2)),sm);s=0;sm=0;}}}
