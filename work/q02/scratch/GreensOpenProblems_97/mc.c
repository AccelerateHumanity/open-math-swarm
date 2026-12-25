// unbiased sequential importance sampling estimate of T(n): random free column in rows 1..k-1, then exact DFS
// usage: mc n k samples seed ; prints mean, standard error (row 0 at column 0, times n)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u;int n;u F,S;
static u rnd(){S^=S<<13;S^=S>>7;S^=S<<17;return S*2685821657736338717ULL;}
#define L(x) ((((x)<<1)|((x)>>(n-1)))&F)
#define R(x) ((((x)>>1)|((x)<<(n-1)))&F)
static u go(int r,u c,u d,u e){ if(r==n)return 1;u s=0,f=F&~(c|d|e);
 while(f){u b=f&-f;f^=b;s+=go(r+1,c|b,L(d|b),R(e|b));}return s;}
int main(int a,char**v){n=atoi(v[1]);int k=atoi(v[2]);long N=atol(v[3]);S=88172645463325252ULL+7919*atol(v[4]);F=(1ULL<<n)-1;
 double m=0,q=0;for(int i=0;i<20;i++)rnd();
 for(long t=0;t<N;t++){u c=1,d=L(1ULL),e=R(1ULL);double w=n;
  for(int r=1;r<k;r++){u f=F&~(c|d|e);int p=__builtin_popcountll(f);if(!p){w=0;break;}w*=p;int j=(rnd()>>32)%p;while(j--)f&=f-1;u b=f&-f;c|=b;d=L(d|b);e=R(e|b);}
  if(w>0)w*=go(k,c,d,e);m+=w;q+=w*w;}
 m/=N;q=sqrt((q/N-m*m)/N);double p=exp(3*lgamma(n+1)-2*n*log(n)+3*log(n)-1.5);
 printf("n=%d k=%d N=%ld est=%.5g ratio=%.4f se=%.4f\n",n,k,N,m,m/p,q/p);}
