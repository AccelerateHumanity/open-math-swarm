// number of toroidal n-queens placements; first queen fixed at column 0, times n
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u;int n;u F;
static u go(int r,u c,u d,u e){ if(r==n)return 1; u s=0,f=F&~(c|d|e);
 while(f){u b=f&-f;f^=b;u D=d|b,E=e|b; D=((D<<1)|(D>>(n-1)))&F;E=((E>>1)|(E<<(n-1)))&F;s+=go(r+1,c|b,D,E);}return s;}
int main(int a,char**v){n=atoi(v[1]);F=(1ULL<<n)-1;u b=1;printf("%d %llu\n",n,n*go(1,1,((b<<1)|(b>>(n-1)))&F,((b>>1)|(b<<(n-1)))&F));}
