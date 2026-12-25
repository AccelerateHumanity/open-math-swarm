// annealing: minimise number of good (K+1)-sets, K=(n-1)/3.  usage: sa n seconds seed T0 T1 iters [K]
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,K; u64 A[2][64]; int th[2][64]; long cnt,lim; mt19937_64 rng;
// good: popc(A[c][v]&X)<=th = floor(deg/2)
static void rec(u64 X,u64 cand,int sz){ // cand: vertices > last, possibly addable
  if(cnt>=lim) return;
  if(sz==K+1){cnt++;return;}
  // filter candidates
  u64 C=0; 
  for(u64 t=cand;t;t&=t-1){int v=__builtin_ctzll(t); if(__builtin_popcountll(A[0][v]&X)<=th[0][v]&&__builtin_popcountll(A[1][v]&X)<=th[1][v]) C|=1ull<<v;}
  // saturated members of X forbid their nbrs
  for(u64 t=X;t;t&=t-1){int v=__builtin_ctzll(t); for(int c=0;c<2;c++) if(__builtin_popcountll(A[c][v]&X)>=th[c][v]) C&=~A[c][v];}
  if(sz+__builtin_popcountll(C)<K+1) return;
  if(sz==K){cnt+=__builtin_popcountll(C);return;}
  while(C){ if(sz+__builtin_popcountll(C)<K+1) return; int v=__builtin_ctzll(C); C&=C-1; rec(X|1ull<<v,C,sz+1);}
}
long eval(long L){cnt=0;lim=L;for(int v=0;v<n;v++)for(int c=0;c<2;c++)th[c][v]=__builtin_popcountll(A[c][v])/2; rec(0,(n==64?~0ull:(1ull<<n)-1),0);return cnt;}
int get(int u,int v){return (A[0][u]>>v&1)?1:(A[1][u]>>v&1)?2:0;}
void setc(int u,int v,int x){for(int c=0;c<2;c++){A[c][u]&=~(1ull<<v);A[c][v]&=~(1ull<<u);} if(x){A[x-1][u]|=1ull<<v;A[x-1][v]|=1ull<<u;}}
void show(){for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(get(u,v))printf("%d-%d%c ",u,v,"_rb"[get(u,v)]);puts("");}
int main(int c,char**a){n=atoi(a[1]);double sec=atof(a[2]);rng.seed(atoi(a[3]));double T0=atof(a[4]),T1=atof(a[5]);long it=atol(a[6]);K=c>7?atoi(a[7]):(n-1)/3;
 auto t0=chrono::steady_clock::now(); long best=1e15; uniform_real_distribution<double> U(0,1); vector<long> fin;
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<sec){ memset(A,0,sizeof A); double p=min(1.0,(4+rng()%5)/(double)(n-1));
  for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(U(rng)<p) setc(u,v,1+rng()%2);
  long e=eval(1e9),rb=e;
  for(long i=0;i<it;i++){ if((i&255)==0&&el()>sec)break; double T=T0*pow(T1/T0,(double)i/it);
   int m=1+rng()%3; int us[4],vs[4],o[4]; int pu=rng()%n;
   for(int j=0;j<m;j++){int u=(j&&rng()%2)?pu:rng()%n,v;do v=rng()%n;while(v==u); us[j]=u;vs[j]=v;pu=v;o[j]=get(u,v);int x=(o[j]+1+rng()%2)%3; if(j&&rng()%2)x=o[0]; setc(u,v,x);}
   // accept iff log(e'+1)-log(e+1) <= -T log U
   double L=(e+1)*exp(-T*log(U(rng)+1e-18)); long lm=(long)min(1e9,floor(L)); long f=eval(lm+0);
   if(f+1<=L){e=f; if(e<rb)rb=e; if(e==0){printf("FOUND n=%d K=%d\n",n,K);show();fflush(stdout);return 0;}}
   else for(int j=m-1;j>=0;j--)setc(us[j],vs[j],o[j]);
   if(e<best){best=e;printf("n=%d best %ld t=%.0f: ",n,best,el());if(best<40)show();else puts("");fflush(stdout);}
  } fin.push_back(rb);}
 sort(fin.begin(),fin.end());printf("n=%d runs %zu best:",n,fin.size());for(size_t i=0;i<min<size_t>(15,fin.size());i++)printf(" %ld",fin[i]);puts("");}
