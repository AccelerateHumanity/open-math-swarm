// For coprime 3<=a<=200, 3<=b<=40: g via descent from 40ab (bound valid by paper Thm 6.5 since ab<71280), ratio g(a,c)/g(a,b).
#include <stdio.h>
static long gcd(long u,long v){while(v){long t=u%v;u=v;v=t;}return u;}
static int rep(long a,long b,long n){for(long x=0;a*x<=n;x++){long r=n-a*x;if(r%b==0&&gcd(x,r/b)==1)return 1;}return 0;}
static long g(long a,long b){long n=40*a*b;while(rep(a,b,n))n--;return n;}
int main(){double mx=0;long ma=0,mb=0;
 for(long a=3;a<=200;a++)for(long b=3;b<=40;b++){if(gcd(a,b)!=1)continue;long c=b+1;while(gcd(c,a)!=1)c++;
  double r=(double)g(a,c)/g(a,b);if(r>mx){mx=r;ma=a;mb=b;} if(r>5)printf("VIOLATION %ld %ld %f\n",a,b,r);}
 printf("max ratio %f at a=%ld b=%ld\n",mx,ma,mb);}
