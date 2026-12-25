#include "a.h"
int main(int c,char**v){int n=atoi(v[1]);ll lim=atoll(v[2]);int E=n*(n-1)/2;mt19937_64 r(7);bool ex=lim==0;ll tot=ex?1ll<<E:lim;
 ll cnt=0,bad=0,badMin=0,badMinAll=0,badSumMin=0,badLe=0,bad3=0,badmaxin=0,trans=0;int shown=0;
 for(ll q=0;q<tot;q++){ll x=ex?q:r();u32 T[16]={0};int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)if(x>>k&1)T[i]|=1u<<j;else T[j]|=1u<<i;
  if(!strongT(n,T))continue;cnt++;ll N[16][16];paths(n,T,N);
  auto ok=[&](int u,int w){return N[w][u]>=N[u][w];};
  int md=99;for(int i=0;i<n;i++)md=min(md,__builtin_popcount(T[i]));
  bool any=0,mall=1,many=0,sum=1,le=0,eq3=0;
  for(int u=0;u<n;u++){int d=__builtin_popcount(T[u]);bool a=0;ll S=0;for(int w=0;w<n;w++)if(T[u]>>w&1){if(ok(u,w)){a=1;any=1;}
     S+=N[w][u]-N[u][w];}
    if(d==md){many|=a;mall&=a;sum&=(S>=0);} }
  bool alle=1;for(int u=0;u<n;u++)for(int w=0;w<n;w++)if(T[u]>>w&1){int du=__builtin_popcount(T[u]),dw=__builtin_popcount(T[w]);if(dw>=du&&!ok(u,w))alle=0;}
  bad+=!any;badMin+=!many;badMinAll+=!mall;badSumMin+=!sum;badLe+=!alle;
  if(!any){printf("COUNTEREXAMPLE n=%d",n);for(int i=0;i<n;i++)printf(" %u",T[i]);puts("");}
 }
 printf("n=%d strong=%lld noarc=%lld | no min-outdeg vertex works=%lld, some min vertex fails=%lld, sum<0 at some min vertex=%lld, some arc with d(w)>=d(u) fails=%lld\n",n,cnt,bad,badMin,badMinAll,badSumMin,badLe);}
