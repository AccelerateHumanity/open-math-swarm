// two minimal elements 0,1 ; x = n-1 top-token above both. others 2..n-2. maximise both/neither over posets, exact counting.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int n; mt19937_64 R;
typedef array<U,16> P;
static inline int fin(const int*e,int m,const U*dn){int a[16],l=0;for(int t=0;t<m;t++){int c=e[t];int i=l;for(;i>0;i--){if(dn[c]>>a[i-1]&1){int v=a[i-1];a[i]=c;c=v;}else a[i]=a[i-1];}a[0]=c;l++;}return a[0];}
void ev(const P&dn,long&b,long&ne,long&t1,long&t2){b=ne=t1=t2=0;int m=n-1;int g[16],h[16];vector<int>p(m-1);iota(p.begin(),p.end(),1);
 // star=1
 do{for(int i=0;i<m-1;i++){g[i]=p[i];h[i]=p[i]==1?0:p[i];}g[m-1]=h[m-1]=n-1;
  bool A=dn[fin(g,m,dn.data())]&1, B=dn[fin(h,m,dn.data())]>>1&1; t1+=A;t2+=B; if(A&&B)b++; if(!A&&!B)ne++;}while(next_permutation(p.begin(),p.end()));}
void close(P&d){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(d[i]>>j&1)d[i]|=d[j];}
int main(int c,char**v){n=atoi(v[1]);int secs=atoi(v[2]);R.seed(atoi(v[3]));auto t0=time(0);double best=-1;long evals=0;
 while(time(0)-t0<secs){P d{};double q=(R()%100)/150.;for(int i=2;i<n;i++)for(int j=0;j<i;j++)if((R()%1000)/1000.<q)d[i]|=1u<<j;d[n-1]|=3;close(d);
  auto sc=[&](const P&p,long*o){ev(p,o[0],o[1],o[2],o[3]);evals++;return (o[0]+0.02*min(o[2],o[3])/double(1)+1e-9)/(o[1]+1.0);};
  long o[4];double s=sc(d,o);int fail=0;
  while(fail<60&&time(0)-t0<secs){P e=d;int k=1+R()%2;while(k--){int i=2+R()%(n-2),j=R()%i;e[i]^=1u<<j;}e[n-1]|=3;close(e);if(e==d)continue;long o2[4];double s2=sc(e,o2);
   if(s2>=s){if(s2>s)fail=0;else fail++;d=e;s=s2;copy(o2,o2+4,o);}else fail++;}
  double r=o[0]/(o[1]+1e-9);if(o[0]>=o[1])printf("*** VIOLATION both=%ld neither=%ld\n",o[0],o[1]);
  if(r>best){best=r;printf("n=%d both=%ld neither=%ld ratio=%.5f t1=%ld t2=%ld dn:",n,o[0],o[1],r,o[2],o[3]);for(int i=0;i<n;i++)printf(" %u",d[i]);puts("");fflush(stdout);}
 }printf("evals %ld\n",evals);}
