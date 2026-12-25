// graphs on <=32 vertices, adjacency bitmasks
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
static mt19937_64 rng;
struct G{int n; u32 a[32]; bool e(int i,int j)const{return a[i]>>j&1;} void add(int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;} void del(int i,int j){a[i]&=~(1u<<j);a[j]&=~(1u<<i);} 
 int m()const{int s=0;for(int i=0;i<n;i++)s+=__builtin_popcount(a[i]);return s/2;}};
inline u32 full(int n){return n==32?~0u:(1u<<n)-1;}
inline u32 comp(const G&g,u32 al,u32 st){u32 r=st,f=st;while(f){int v=__builtin_ctz(f);f&=f-1;u32 x=g.a[v]&al&~r;r|=x;f|=x;}return r;}
bool conn4(const G&g){int n=g.n;if(n<5)return false;for(int i=0;i<n;i++)if(__builtin_popcount(g.a[i])<4)return false;
 u32 F=full(n);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){u32 al=F&~(1u<<i|1u<<j|1u<<k);if(comp(g,al,al&-al)!=al)return false;}return true;}
int ncomp(const G&g,u32 al){int c=0;while(al){al&=~comp(g,al,al&-al);c++;}return c;}
G contract(const G&g,int u,int v){if(u>v)swap(u,v);G h;h.n=g.n-1;u32 lo=(1u<<v)-1;for(int i=0,j=0;i<g.n;i++){if(i==v)continue;u32 x=g.a[i];if(i==u)x|=g.a[v];if(x>>v&1)x|=1u<<u;x&=~(1u<<v);if(i==u)x&=~(1u<<u);h.a[j++]=(x&lo)|((x>>1)&~lo);}return h;}
// hamilton cycle by backtracking; returns 1 ham, 0 nonham, -1 budget out
struct Ham{const G*g;long b;int n;
 bool rec(int v,u32 left){ // path from 0 to v; left=unvisited
  if(--b<0)return false;
  if(!left)return g->a[v]&1;
  u32 al=left; if(comp(*g,al,al&-al)!=al)return false;
  if(!(g->a[0]&left))return false;
  u32 av=left|1u|(1u<<v);u32 force=0;for(u32 t=left;t;t&=t-1){int w=__builtin_ctz(t);int d=__builtin_popcount(g->a[w]&av);if(d<2)return false;if(d==2&&v!=0&&(g->a[w]>>v&1))force|=1u<<w;}
  if(__builtin_popcount(force)>1 )return false;
  u32 c=force?force:(g->a[v]&left);
  pair<int,int> o[32];int k=0;for(;c;c&=c-1){int w=__builtin_ctz(c);o[k++]={__builtin_popcount(g->a[w]&left),w};}
  sort(o,o+k);for(int i=0;i<k;i++){int w=o[i].second;if(rec(w,left&~(1u<<w)))return true;if(b<0)return false;}
  return false;}
 int run(const G&G_,long B){g=&G_;b=B;n=G_.n;bool r=rec(0,full(n)&~1u);return r?1:(b<0?-1:0);}};
bool bipC4(const G&g,u32 T){ // T side k, S side k+1, bipartite graph between contains 4-conn spanning subgraph with S degree 4?
 G h=g;u32 S=full(g.n)&~T;for(int i=0;i<g.n;i++)h.a[i]&=(T>>i&1)?S:T;if(!conn4(h))return false;
 for(int tr=0;tr<30;tr++){G q=h;vector<pair<int,int>>E;bool ok=true;for(u32 s=S;s;s&=s-1){int v=__builtin_ctz(s);for(u32 t=h.a[v];t;t&=t-1)E.push_back({v,__builtin_ctz(t)});}
  shuffle(E.begin(),E.end(),rng);for(auto&p:E){if(__builtin_popcount(q.a[p.first])<=4||__builtin_popcount(q.a[p.second])<=4)continue;q.del(p.first,p.second);if(!conn4(q))q.add(p.first,p.second);}
  for(u32 s=S;s;s&=s-1)if(__builtin_popcount(q.a[__builtin_ctz(s)])!=4){ok=false;}
  if(ok)return true;}
 return false;}
bool hasC(const G&g){int n=g.n;if(n<9||n%2==0)return false;int k=(n-1)/2;u32 F=full(n);u32 T=(1u<<k)-1;u32 lim=1u<<n;
 while(T<lim){bool ok=true;u32 S=F&~T;for(int i=0;i<n&&ok;i++)ok=__builtin_popcount(g.a[i]&((T>>i&1)?S:T))>=4;if(ok&&bipC4(g,T))return true;
  u32 c=T&-T,r=T+c;T=(((r^T)>>2)/c)|r;}
 return false;}
u64 key(const G&g){ // cheap iso-ish hash (refinement)
 u64 c[32];for(int i=0;i<g.n;i++)c[i]=1;for(int r=0;r<4;r++){u64 d[32];for(int i=0;i<g.n;i++){u64 s=c[i]*0x9E3779B97F4A7C15ull;for(u32 t=g.a[i];t;t&=t-1){u64 x=c[__builtin_ctz(t)];x^=x>>31;x*=0xBF58476D1CE4E5B9ull;x^=x>>29;s+=x;}d[i]=s;}memcpy(c,d,sizeof c);}
 u64 s=g.n;for(int i=0;i<g.n;i++){u64 x=c[i];x^=x>>30;x*=0x94D049BB133111EBull;x^=x>>31;s+=x;}return s;}
string str(const G&g){string s=to_string(g.n)+":";for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(g.e(i,j))s+=" "+to_string(i)+"-"+to_string(j);return s;}
// labelled-dedupe key
struct GK{bool operator()(const G&x,const G&y)const{if(x.n!=y.n)return x.n<y.n;return memcmp(x.a,y.a,4*x.n)<0;}};
// search quotients for a C-minor. returns 1 found, 0 exhaustive none, -1 budget
int Cminor(const G&g0,long maxlev){ if(hasC(g0))return 1; vector<G> L{g0};bool trunc=false;
 while(!L.empty()&&L[0].n>9){vector<G>N;unordered_set<u64>seen;for(auto&g:L)for(int i=0;i<g.n;i++)for(u32 t=g.a[i]>>(i+1)<<(i+1)&(i==31?0:~0u);t;t&=t-1){int j=__builtin_ctz(t);if(j<=i)continue;G h=contract(g,i,j);
    // full label hash (exact enough): refinement key would risk false merge; use FNV over labelled adjacency
    u64 k=1469598103934665603ull;for(int x=0;x<h.n;x++){k^=h.a[x];k*=1099511628211ull;k^=k>>32;}
    if(seen.insert(k).second){ if(hasC(h))return 1; N.push_back(h);} }
  if((long)N.size()>maxlev){shuffle(N.begin(),N.end(),rng);N.resize(maxlev);trunc=true;}
  L.swap(N);}
 return trunc?-1:0;}
