// search for tournaments where vertex 0 has min outdegree d, out-set {1..d}, maximising sum N(0,w)/sum N(w,0)
#include "a.h"
int main(int c,char**v){int n=atoi(v[1]),d=atoi(v[2]);double secs=atof(v[3]);mt19937_64 r(atoi(v[4]));auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 // paths from u only: count ending in O (nontriv) vs I; per end
 static ll D[1<<16][16];double best=0,bestmin=0;
 auto ev=[&](u32*T,double&mn){ll e[16]={0},cy[16]={0};int m=n-1; // vertices 1..n-1, bits shift
  // e[w]=N(0,w); cy[w]=N(w,0) = paths from w in T-0 ending in I
  ll S[16][16];for(int w=1;w<=d;w++)cy[w]=0;
  for(int s=1;s<=d;s++){for(u32 M=1;M<(1u<<m);M++){if(!(M>>(s-1)&1))continue;for(u32 a=M;a;a&=a-1){int x=__builtin_ctz(a);u32 p=M&~(1u<<x);ll q=0;if(!p)q=(x==s-1);else if(p>>(s-1)&1)for(u32 b=p;b;b&=b-1){int f=__builtin_ctz(b);if(T[f+1]>>(x+1)&1)q+=D[p][f];}
     D[M][x]=q;if(x+1<=d)e[x+1]+=q;else cy[s]+=q;}}}
  double A=0,B=0;mn=1e18;for(int w=1;w<=d;w++){A+=e[w];B+=cy[w];mn=min(mn,(double)e[w]/max<ll>(cy[w],1));}return A/B;};
 auto okd=[&](u32*T){for(int i=1;i<n;i++)if(__builtin_popcount(T[i])<d)return false;return true;};
 int mode=atoi(v[5]);
 while(el()<secs){u32 T[16]={0};for(int i=1;i<=d;i++)T[0]|=1u<<i;for(int i=d+1;i<n;i++)T[i]|=1;
  double pb=0.5;for(int i=1;i<n;i++)for(int j=i+1;j<n;j++)if(r()&1)T[i]|=1u<<j;else T[j]|=1u<<i;if(!okd(T))continue;
  double mn,f=ev(T,mn);if(mode)f=mn;int L=3000;for(int it=0;it<L&&el()<secs;it++){double Te=0.05*pow(0.01,(double)it/L);u32 S[16];memcpy(S,T,sizeof S);int k=1+r()%3;while(k--){int i=1+r()%(n-1),j=1+r()%(n-1);if(i==j){k++;continue;}T[i]^=1u<<j;T[j]^=1u<<i;}
   if(!okd(T)){memcpy(T,S,sizeof S);continue;}double g=ev(T,mn);if(mode)g=mn;
   if(g>best){best=g;printf("n=%d d=%d mode=%d best ratio %.5f T=",n,d,mode,g);for(int i=0;i<n;i++)printf(" %u",T[i]);puts("");fflush(stdout);}
   if(g>=f||exp((log(g+1e-9)-log(f+1e-9))/Te)>(r()%1000000)/1e6)f=g;else memcpy(T,S,sizeof S);}}
}
