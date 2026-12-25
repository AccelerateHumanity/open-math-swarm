#include "a.h"
int main(int c,char**v){int n=atoi(v[1]);double secs=atof(v[2]);mt19937_64 r(atoi(v[3]));auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int gb=999;double gm=1e9;
 auto ev=[&](u32*T,int&b,double&mx){ll N[16][16];paths(n,T,N);double f=0;b=0;mx=-1e9;for(int u=0;u<n;u++)for(int w=0;w<n;w++)if(T[u]>>w&1){double l=log((double)max(N[w][u],0ll)+1e-9)-log((double)N[u][w]);if(N[w][u]>=N[u][w])b++;mx=max(mx,l);f+=log1p(exp(8*l));}return f;};
 while(el()<secs){u32 T[16]={0};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(r()&1)T[i]|=1u<<j;else T[j]|=1u<<i;if(!strongT(n,T))continue;
  int b;double mx;double f=ev(T,b,mx);double Te=3;int L=n*n*12;for(int it=0;it<L&&el()<secs;it++){Te=3*pow(0.02,(double)it/L);
   u32 S[16];memcpy(S,T,sizeof S);int k=1+(r()%3==0);while(k--){int i=r()%n,j=r()%n;if(i==j){k++;continue;}T[i]^=1u<<j;T[j]^=1u<<i;}
   if(!strongT(n,T)){memcpy(T,S,sizeof S);continue;}
   int b2;double m2;double g=ev(T,b2,m2);if(b2<gb||(b2==gb&&m2<gm)){gb=b2;gm=m2;printf("n=%d goodarcs=%d maxlog=%.4f f=%.2f T=",n,b2,m2,g);for(int i=0;i<n;i++)printf(" %u",T[i]);puts("");fflush(stdout);}
   if(g<=f||exp((f-g)/Te)>(r()%1000000)/1e6)f=g;else memcpy(T,S,sizeof S);}
 }}
