// Gr(l): least N with (-1)^(n-1) G_n^(l) > 0 for all n>=N, n<=Nmax; G from (x/log(1+x))^l
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <quadmath.h>
typedef long double R;
int main(int argc,char**argv){
  int l=atoi(argv[1]); int N=atoi(argv[2]);
  std::vector<R> g(N+1),h(N+1);
  for(int n=0;n<=N;n++) g[n]=(R)((n%2)?-1:1)/(R)(n+1); // log(1+x)/x
  // h = g^{-l}: n h_n g_0 = sum_{k=1}^n ((-l)k - (n-k)) g_k h_{n-k}
  h[0]=1;
  for(int n=1;n<=N;n++){ R s=0; for(int k=1;k<=n;k++) s+= ((R)(-l)*k-(R)(n-k))*g[k]*h[n-k]; h[n]=s/(R)n; }
  int last=-1; // last n with wrong sign
  for(int n=0;n<=N;n++){ R v=((n%2)?h[n]:-h[n]); if(!(v>0)) last=n; }
  printf("l=%d N=%d Gr<=%d (last bad %d)  h[N]=%.6e\n",l,N,last+1,last,(double)h[N]);
  // print signs near last
  for(int n=(last>3?last-3:0);n<=last+3&&n<=N;n++) printf(" n=%d G=%.6e\n",n,(double)h[n]);
}
