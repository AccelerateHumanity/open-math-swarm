// stdin: graph6 graphs H of order n. Output: all G=H+v up to isomorphism with
// v of minimum degree in G, e(G)>=emin, and G and its complement K6-minor-free.
#include "k6.h"
#include <nauty/nauty.h>
#include <unordered_set>
#include <string>
int main(int c,char**v){int emin=atoi(v[1]);char b[99],o[40];u16 a[16];
 std::unordered_set<std::string> seen;long in=0,tests=0,ok=0;
 static DEFAULTOPTIONS_GRAPH(opt);opt.getcanon=TRUE;statsblk st;int lab[16],ptn[16],orb[16];graph g[16],h[16];
 while(fgets(b,99,stdin)){int n=readg6(b,a);in++;int e=0,dmin=99;for(int i=0;i<n;i++){int d=PC(a[i]);e+=d;dmin=std::min(dmin,d);}e/=2;
  int N=n+1;
  for(int s=0;s<(1<<n);s++){int k=PC(s);if(e+k<emin||k>dmin+1)continue;
   bool good=true;for(int i=0;i<n&&good;i++)if(PC(a[i])+(s>>i&1)<k)good=false; if(!good)continue;
   u16 x[16];for(int i=0;i<n;i++)x[i]=a[i]|((s>>i&1)<<n);x[n]=s;tests++;
   if(!biFree(x,N))continue;ok++;
   for(int i=0;i<N;i++){g[i]=0;for(int j=0;j<N;j++)if(x[i]>>j&1)g[i]|=bit[j];}
   densenauty(g,lab,ptn,orb,&opt,&st,1,N,h);
   for(int i=0;i<N;i++){x[i]=0;for(int j=0;j<N;j++)if(h[i]&bit[j])x[i]|=1<<j;}
   writeg6(x,N,o); if(seen.insert(o).second)puts(o);}}
 fprintf(stderr,"in %ld tests %ld ok %ld distinct %zu\n",in,tests,ok,seen.size());}
