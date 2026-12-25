#include "atu.h"
// partial paths F with [A;F] in K_n: is there always a completion?
struct G{int n;const M*A;Holes h;long long node[13],dead[13],dead0[13];bool strong;signed char F[13][12];
 bool K(int k){ if(!strong)return true;V c[12];for(int j=0;j<n;j++){alignas(16) signed char t[16]={0};for(int i=0;i<n;i++)t[i]=A->a[i][j];for(int i=0;i<k;i++)t[n+i]=F[i][j];c[j]=_mm_load_si128((V*)t);}return gh(c,n,(1u<<n)-1);}
 void setF(int k,int i,int j,int e){memset(F[k],0,12);F[k][i]=1;F[k][j]=e?-1:1;}
 int rec(int k,unsigned used){node[k]++;int r=0,kids=0;
  if(k==n-1){for(int e=0;e<2;e++)if(h.add(k,h.L[h.path[n-1]][0][e])){setF(k,h.path[n-1],0,e);if(n+k+1<=16&&!K(k+1))continue;r=1;kids=1;}}
  else for(int j=1;j<n;j++)if(!(used>>j&1))for(int e=0;e<2;e++)if(h.add(k,h.L[h.path[k]][j][e])){setF(k,h.path[k],j,e);if(!K(k+1))continue;kids++;h.path[k+1]=j;r|=rec(k+1,used|1u<<j);}
  if(!r)dead[k]++;if(!kids)dead0[k]++;return r;}
 void run(const M&a,const M&B,bool st){A=&a;n=a.n;strong=st;h.run(B,1);memset(node,0,sizeof node);memset(dead,0,sizeof dead);memset(dead0,0,sizeof dead0);
  for(int s=0;s<n;s++){ // start at s: relabel by using path[0]=s ; only s=0 closes at 0, so swap roles through a permuted copy
   if(s)break; h.s[0].assign(1,_mm_setzero_si128());h.id[0].assign(1,0);h.path[0]=0;rec(0,1);}}
};
int main(int c,char**v){int N=atoi(v[1]);vector<M> cur;M A;A.n=2;A.a[0][0]=A.a[0][1]=A.a[1][0]=1;A.a[1][1]=-1;cur.push_back(A);static G g;
 for(int n=3;n<=N;n++){unordered_set<u64> seen;vector<M> nx;for(auto&C:cur)extend(C,[&](const M&A){if(seen.insert(inv(A)).second)nx.push_back(A);return true;});cur=nx;
  for(int st=0;st<2;st++){long long a[13]={0},b[13]={0},d[13]={0};for(auto&A:nx){M B;inv2(A,B);g.run(A,B,st);for(int i=0;i<n;i++)a[i]+=g.node[i],b[i]+=g.dead[i],d[i]+=g.dead0[i];
     if(st&&n<=5){pr(A);for(int e=0;e<2;e++)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){g.h.s[0].assign(1,_mm_setzero_si128());g.h.id[0].assign(1,0);g.setF(0,i,j,e);if(g.K(1))printf("  %d%c%d",i,"+-"[e],j);}puts("");}}
   printf("n=%d strong=%d depth: nodes/dead/stuck",n,st);for(int i=0;i<n;i++)printf("  %lld/%lld/%lld",a[i],b[i],d[i]);puts("");fflush(stdout);}}}
