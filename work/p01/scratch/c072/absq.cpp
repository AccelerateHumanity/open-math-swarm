// min number of distinct abelian-square factors over binary words with x a's, n letters (Conjecture 13 of 2604.23188)
// DFS adding letters; new abelian squares ending at the last letter are suffixes; distinct test by hashed set.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n; int best[64]; int tgt[64]; string wit[64]; long long nodes;
struct HS{ vector<u> s; } ;
static u stk[4096]; int sp=0;
int P[64]; 
int maxt;
int targ(int x,int n){ return (x+2)/4+(n-x+2)/4; }
void rec(int len,u w,int a){ nodes++;
  // prune: for all reachable x count must be < target
  bool ok=false; for(int x=max(4,a); x<=n/2 && x<=a+n-len; x++) if(sp<best[x]) {ok=true;break;}
  for(int x=max(4,a); !ok&&x<=n-4 && x<=a+n-len; x++) if(sp<best[x]) ok=true;
  if(!ok) return;
  if(len==n){ if(a>=4&&a<=n-4&&sp<best[a]){best[a]=sp; wit[a]=""; for(int i=n-1;i>=0;i--) wit[a]+=((w>>i)&1)?'a':'b';} return;}
  for(int c=0;c<2;c++){ if(len==0&&c==1) ; u v=w<<1|c; int A=a+c; int L=len+1; P[L]=A; int s0=sp;
    for(int m=1;2*m<=L;m++) if(2*P[L-m]==P[L]+P[L-2*m]){ u h=(v&((2*m==64)?~0ULL:((1ULL<<2*m)-1)))|(1ULL<<(2*m)); bool f=false; for(int i=0;i<s0;i++) if(stk[i]==h){f=true;break;} if(!f) stk[sp++]=h; if(sp>=maxt) break;}
    if(sp<maxt) rec(L,v,A); sp=s0; } }
int main(int c,char**v){ int lo=atoi(v[1]),hi=atoi(v[2]); for(n=lo;n<=hi;n++){ maxt=0; for(int x=0;x<=n;x++){best[x]=targ(x,n); if(x>=4&&x<=n-4) maxt=max(maxt,best[x]);} nodes=0; P[0]=0; sp=0; rec(0,0,0); printf("n=%d nodes=%lld",n,nodes); for(int x=4;x<=n-4;x++) if(best[x]<targ(x,n)) printf(" CE x=%d %d<%d %s",x,best[x],targ(x,n),wit[x].c_str()); puts(""); fflush(stdout);} }
