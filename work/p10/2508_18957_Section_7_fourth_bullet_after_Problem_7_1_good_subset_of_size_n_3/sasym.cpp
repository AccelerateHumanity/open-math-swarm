// annealing over graphs invariant under a group acting freely with k orbits (+f fixed points): Z_m, or dihedral of order m (type D)
// usage: sasym type(Z|D) m k f seconds seed T0 T1 iters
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

vector<vector<int>> perms;
int main(int c,char**a){char ty=a[1][0];int m=atoi(a[2]),k=atoi(a[3]),f=atoi(a[4]);double sec=atof(a[5]);rng.seed(atoi(a[6]));double T0=atof(a[7]),T1=atof(a[8]);long it=atol(a[9]);
 n=m*k+f;K=(n-1)/3; int h=m/2;
 auto mul=[&](int x,int y){ if(ty=='Z')return (x+y)%m; int r1=x%h,s1=x/h,r2=y%h,s2=y/h; return ((r1+(s1?h-r2:r2))%h)+h*(s1^s2);};
 for(int g=0;g<m;g++){vector<int>p(n);for(int o=0;o<k;o++)for(int x=0;x<m;x++)p[o*m+x]=o*m+mul(g,x);for(int i=0;i<f;i++)p[m*k+i]=m*k+i;perms.push_back(p);}
 vector<vector<pair<int,int>>> orb; set<pair<int,int>> seen;
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(!seen.count({u,v})){set<pair<int,int>>s;for(auto&p:perms)s.insert({min(p[u],p[v]),max(p[u],p[v])});seen.insert(s.begin(),s.end());orb.emplace_back(s.begin(),s.end());}
 int M=orb.size(); vector<int> col(M),deg1(M); vector<double> dg(M); for(int i=0;i<M;i++)dg[i]=2.0*orb[i].size()/n;
 auto put=[&](int i,int x){col[i]=x;for(auto&e:orb[i])setc(e.first,e.second,x);};
 auto t0=chrono::steady_clock::now(); uniform_real_distribution<double> U(0,1); long best=1e15; vector<long> fin;
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<sec){ memset(A,0,sizeof A); double tot=0;for(double d:dg)tot+=d; double p=min(1.0,(4+rng()%5)/tot);
  for(int i=0;i<M;i++)put(i,U(rng)<p?1+rng()%2:0);
  long cap=2000000; long e=eval(cap),rb=e;
  for(long i=0;i<it;i++){ if((i&15)==0&&el()>sec)break; double T=T0*pow(T1/T0,(double)i/it); int q=1+rng()%3; int id[3],o[3];
   for(int j=0;j<q;j++){id[j]=rng()%M;o[j]=col[id[j]];put(id[j],j&&rng()%2?o[0]:(o[j]+1+rng()%2)%3);}
   double L=(e+1)*exp(-T*log(U(rng)+1e-18)); long lm=(long)min((double)cap,floor(L)); long x=eval(max(1l,lm));
   if(x+1<=L||x>=cap&&e>=cap){e=x;if(e<rb)rb=e;if(e==0){printf("FOUND n=%d K=%d %c m=%d k=%d f=%d\n",n,K,ty,m,k,f);show();fflush(stdout);return 0;}}
   else for(int j=q-1;j>=0;j--)put(id[j],o[j]);
   if(e<best){best=e; if(best<20){printf("best %ld ",best);show();}}
  } fin.push_back(rb);}
 sort(fin.begin(),fin.end());printf("%c m=%d k=%d f=%d n=%d K=%d runs %zu best:",ty,m,k,f,n,K,fin.size());for(size_t i=0;i<min<size_t>(8,fin.size());i++)printf(" %ld",fin[i]);puts("");}
