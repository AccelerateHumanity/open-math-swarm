// Simulated annealing for O'Neill's eventown supersaturation conjecture, symplectic model.
// odd n=2k+1: points of F_2^{2k}, multiplicity <=1.  even n=2k: points of F_2^{2k-2}, multiplicity <=2.
// M=2^k. f(m) = (M/2) sum m - e(m); conjecture <=> f <= M^2/2 whenever M < sum m <= 2M - 2^{floor(n/4)}.
// usage: sa n restarts stepsPerPoint seed
#include <bits/stdc++.h>
using namespace std; int r,V,cap,M,amax; mt19937_64 R;
inline int B(int x,int y){int m=(1<<r)-1;return __builtin_parity(((x>>r)&y&m)^((y>>r)&x&m));}
int main(int c,char**v){int n=atoi(v[1]);long rs=atol(v[2]);double spp=atof(v[3]);R.seed(atol(v[4]));
 int k=n/2;M=1<<k; if(n%2){r=k;cap=1;}else{r=k-1;cap=2;} V=1<<(2*r); amax=2*M-(1<<(n/4));
 vector<vector<int>> nb(V);for(int x=0;x<V;x++)for(int y=0;y<V;y++)if(B(x,y))nb[x].push_back(y);
 long T2=(long)M*M/2; vector<long> best(2*M*cap+5+V*cap,LONG_MIN); long gbest=LONG_MIN;
 for(long t=0;t<rs;t++){vector<int>m(V,0),D(V,0);long a=0,f=0;
  int mode=R()%3; // 0 empty,1 lagrangian-like random isotropic start,2 random
  if(mode==2){for(int x=0;x<V;x++)if(R()%V< (unsigned)(M+R()%M)/cap){m[x]=1;}}
  if(mode==1){// random Lagrangian: greedily add orthogonal vectors
    vector<int>L={0};for(int q=0;q<V*4&&(int)L.size()<(1<<r);q++){int y=R()%V;bool ok=1;for(int z:L)if(B(z,y)||z==y){ok=0;break;}if(ok){int s=L.size();for(int i=0;i<s;i++)L.push_back(L[i]^y);}}
    for(int z:L)m[z]=cap;}
  for(int x=0;x<V;x++)for(int y:nb[x])D[x]+=m[y];
  for(int x=0;x<V;x++){a+=m[x];f+=(long)m[x]*M/2;} {long e=0;for(int x=0;x<V;x++)e+=(long)m[x]*D[x];f-=e/2;}
  double T0=(M/2.0)*pow(10,-(R()%3000)/1000.0); long steps=(long)(spp*V);
  for(long q=0;q<steps;q++){int x=R()%V;int dir=(R()&1)?1:-1;if(m[x]+dir<0||m[x]+dir>cap)dir=-dir;if(m[x]+dir<0||m[x]+dir>cap)continue;if(a+dir>amax)continue;
   long g=dir*((long)M/2-D[x]); double T=T0*(1-(double)q/steps)+1e-3;
   if(g>=0||exp(g/T)*4294967296.0>(double)(R()&0xffffffffULL)){m[x]+=dir;a+=dir;f+=g;for(int y:nb[x])D[y]+=dir;
     if(f>best[a]){best[a]=f;} if(a>M&&f>T2){printf("COUNTEREXAMPLE n=%d a=%ld f=%ld:",n,a,f);for(int z=0;z<V;z++)if(m[z])printf(" %d^%d",z,m[z]);puts("");fflush(stdout);return 0;}}}
 }
 printf("n=%d M=%d target f<=%ld; best f by size a (s=a-M), deficit = target-best:\n",n,M,T2);
 for(int a=M+1;a<=amax;a++)if(best[a]>LONG_MIN)printf("s=%d:%ld ",a-M,T2-best[a]);puts("");}
