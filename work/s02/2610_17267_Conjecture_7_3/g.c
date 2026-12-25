// g(a,b): largest n not of form a*x+b*y, x,y>=0, gcd(x,y)=1 (gcd(x,0)=x).
// Marks all representable n <= L, prints largest unmarked n <= L.
#include <stdio.h>
#include <stdlib.h>
static long gcd(long u,long v){while(v){long t=u%v;u=v;v=t;}return u;}
int main(int c,char**v){long a=atol(v[1]),b=atol(v[2]),L=atol(v[3]);
 char*m=calloc(L+1,1);
 for(long x=0;a*x<=L;x++)for(long y=0;a*x+b*y<=L;y++)if(gcd(x,y)==1)m[a*x+b*y]=1;
 long g=-1;for(long n=L;n>=0;n--)if(!m[n]){g=n;break;}
 long cnt=0;for(long n=g;n<=L;n++)if(!m[n])cnt++;
 printf("a=%ld b=%ld L=%ld largest_nonrep=%ld\n",a,b,L,g);return 0;}
