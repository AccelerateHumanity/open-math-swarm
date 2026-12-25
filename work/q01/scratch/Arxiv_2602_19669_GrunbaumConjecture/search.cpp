// graphs on n=t*m+f vertices invariant under Z_m (t free orbits, f fixed points).
// For each graph: compute circumference c and longest path order p by subset DP; report if
// c<=n-2 and all c-subsets carry a cycle, or 2<=p<=n-2 and all p-subsets carry a path.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
int n; u A[24];
long steps;
bool ham(int v,u left,bool cyc,int s){ // left: unvisited
  if(!left) return !cyc || (A[v]>>s&1);
  if(--steps<0) return false;
  u c=A[v]&left; // order by fewest onward
  int o[24],d[24],k=0; while(c){int w=__builtin_ctz(c);c&=c-1;int dd=__builtin_popcount(A[w]&left);int i=k++;while(i&&d[i-1]>dd){d[i]=d[i-1];o[i]=o[i-1];i--;}d[i]=dd;o[i]=w;}
  for(int i=0;i<k;i++) if(ham(o[i],left&~(1u<<o[i]),cyc,s)) return true; return false;}
vector<u> F;
// returns max order; ok = every subset of that order works
int prof(bool cyc,bool&ok){u N=1u<<n;F.assign(N,0);vector<ull>cnt(n+1,0);
 for(int i=0;i<n;i++)F[1u<<i]=1u<<i;
 for(u M=1;M<N;M++){u e=F[M];int pc=__builtin_popcount(M);
  if(pc>1){int lo=__builtin_ctz(M);e=0;for(u r=cyc?M&~(1u<<lo):M;r;r&=r-1){int w=__builtin_ctz(r);if(F[M&~(1u<<w)]&A[w])e|=1u<<w;}F[M]=e;}
  if(cyc){if(pc>=3&&(e&A[__builtin_ctz(M)]))cnt[pc]++;}else if(e)cnt[pc]++;}
 int c=n;while(c>0&&!cnt[c])c--; ull b=1;for(int i=1;i<=c;i++)b=b*(n-c+i)/i; ok=c>0&&cnt[c]==b;return c;}
int main(int a,char**v){int m=atoi(v[1]),t=atoi(v[2]),f=atoi(v[3]);ull lim=atoll(v[4]);double T=atof(v[5]);n=t*m+f;
 int bits=t*(m/2)+t*(t-1)/2*m+t*f+f*(f-1)/2; mt19937_64 R(12345); bool ex=bits<40&&(1ull<<bits)<=lim; ull tot=ex?(1ull<<bits):lim;
 auto t0=chrono::steady_clock::now();ull nh=0,nt=0,hit=0,i=0,deg=0,k1=0;
 for(;i<tot;i++){ if((i&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T)break;
  int dens=2+R()%4; ull x=i; auto bit=[&](){if(ex){bool b=x&1;x>>=1;return b;}return (int)(R()%10)<dens;};
  memset(A,0,sizeof A);auto E=[&](int p,int q){A[p]|=1u<<q;A[q]|=1u<<p;};
  for(int o=0;o<t;o++)for(int d=1;d<=m/2;d++)if(bit())for(int j=0;j<m;j++)E(o*m+j,o*m+(j+d)%m);
  for(int o=0;o<t;o++)for(int q=o+1;q<t;q++)for(int d=0;d<m;d++)if(bit())for(int j=0;j<m;j++)E(o*m+j,q*m+(j+d)%m);
  for(int g=0;g<f;g++){for(int o=0;o<t;o++)if(bit())for(int j=0;j<m;j++)E(t*m+g,o*m+j);for(int h=g+1;h<f;h++)if(bit())E(t*m+g,t*m+h);}
  int md=99;for(int j=0;j<n;j++)md=min(md,__builtin_popcount(A[j])); if(md<3)continue; deg++;
  u full=(1u<<n)-1;steps=20000; if(ham(0,full&~1u,true,0))continue;
  bool ok;int c=prof(true,ok); if(c==n)continue; nh++; if(ok&&c==n-1)k1++;
  if(ok&&c<=n-2){hit++;printf("CYCLE HIT n=%d c=%d:",n,c);for(int j=0;j<n;j++)printf(" %x",A[j]);puts("");}
  int p=prof(false,ok); if(p<n)nt++;
  if(ok&&p>=2&&p<=n-2){hit++;printf("PATH HIT n=%d p=%d:",n,p);for(int j=0;j<n;j++)printf(" %x",A[j]);puts("");}
 }
 printf("m=%d t=%d f=%d n=%d bits=%d %s done=%llu/%llu mindeg3=%llu nonham=%llu hypoham=%llu nontraceable=%llu hits=%llu\n",m,t,f,n,bits,ex?"exhaustive":"random",i,tot,deg,nh,k1,nt,hit);fflush(stdout);}
