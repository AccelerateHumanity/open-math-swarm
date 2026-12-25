// small-graph toolkit: 4-connectivity, hamiltonicity, exact minor-minimality test
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
struct G{int n; u32 a[32]; bool has(int i,int j)const{return a[i]>>j&1;} void add(int i,int j){a[i]|=1u<<j;a[j]|=1u<<i;} void del(int i,int j){a[i]&=~(1u<<j);a[j]&=~(1u<<i);} int m()const{int s=0;for(int i=0;i<n;i++)s+=__builtin_popcount(a[i]);return s/2;}};
static G parse(const string&s){G g;int p=0;g.n=s[p++]-63;memset(g.a,0,sizeof g.a);int b=0,c=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){if(!b){c=s[p++]-63;b=6;}b--;if(c>>b&1)g.add(i,j);}return g;}
static string g6(const G&g){string s;s+=char(63+g.n);int b=0,c=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++){c=c*2+g.has(i,j);if(++b==6){s+=char(63+c);b=c=0;}}if(b)s+=char(63+(c<<(6-b)));return s;}
static bool connR(const G&g,u32 rest){u32 seen=rest&-rest,f=seen;while(f){int v=__builtin_ctz(f);f&=f-1;u32 nw=g.a[v]&rest&~seen;seen|=nw;f|=nw;}return seen==rest;}
static bool mindeg4(const G&g){for(int i=0;i<g.n;i++)if(__builtin_popcount(g.a[i])<4)return false;return true;}
static bool conn4(const G&g){if(g.n<5||!mindeg4(g))return false;u32 all=(g.n==32?~0u:(1u<<g.n)-1);for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)for(int k=j+1;k<g.n;k++)if(!connR(g,all&~(1u<<i|1u<<j|1u<<k)))return false;return true;}
static vector<u32> dpv;
// hamilton cycle: DP over subsets; returns true and fills cyc if wanted
static bool ham(const G&g,vector<int>*cyc=0){int r=g.n-1;u32 N=1u<<r;if(dpv.size()<N)dpv.resize(N);u32*f=dpv.data();memset(f,0,4*(size_t)N);u32 nb0=g.a[r]&(N-1);for(u32 t=nb0;t;t&=t-1)f[t&-t]=t&-t;
 for(u32 M=1;M<N;M++){u32 e=f[M];if(!e)continue;for(u32 t=(N-1)&~M;t;t&=t-1){int v=__builtin_ctz(t);if(g.a[v]&e)f[M|1u<<v]|=1u<<v;}}
 u32 e=f[N-1]&nb0;if(!e)return false;if(cyc){cyc->clear();cyc->push_back(r);u32 M=N-1;while(M){int v=__builtin_ctz(e);cyc->push_back(v);M^=1u<<v;e=f[M]&g.a[v];}}return true;}
static G contract(const G&g,int i,int j){if(i>j)swap(i,j);G h=g;h.a[i]|=h.a[j];for(int v=0;v<g.n;v++)if(h.a[j]>>v&1)h.a[v]|=1u<<i;h.a[i]&=~(1u<<i|1u<<j);u32 lo=(1u<<j)-1;G r;memset(r.a,0,sizeof r.a);r.n=g.n-1;for(int v=0,w=0;v<g.n;v++)if(v!=j){r.a[w++]=(h.a[v]&lo)|((h.a[v]>>1)&~lo);}return r;}
// exact: find 4-connected non-hamiltonian spanning subgraph of h containing the edges in keep
static bool spanNH(const G&h,G keep,G&out){if(!conn4(h))return false;vector<int>c;if(!ham(h,&c)){out=h;return true;}
 for(int i=0;i<(int)c.size();i++){int x=c[i],y=c[(i+1)%c.size()];if(keep.has(x,y))continue;if(__builtin_popcount(h.a[x])>4&&__builtin_popcount(h.a[y])>4){G k=h;k.del(x,y);if(spanNH(k,keep,out))return true;}keep.add(x,y);}return false;}
static bool minReach(const G&g,int need){return true;}
// exact proper-minor search: returns true with a 4-connected nonham proper minor
static bool properMinor(const G&g,G&out,int maxdepth=99){G z;memset(z.a,0,sizeof z.a);z.n=g.n;
 for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(g.has(i,j)){G h=g;h.del(i,j);if(conn4(h)&&!ham(h)){out=h;return true;}}
 vector<G> cur{g};int d=0;while(!cur.empty()&&cur[0].n>9&&d<maxdepth){d++;unordered_set<string> S;vector<G> nx;for(auto&x:cur)for(int i=0;i<x.n;i++)for(int j=i+1;j<x.n;j++)if(x.has(i,j)){G h=contract(x,i,j);string k((char*)h.a,4*h.n);if(!S.insert(k).second)continue;G zz=z;zz.n=h.n;if(spanNH(h,zz,out))return true;nx.push_back(h);}cur.swap(nx);}
 return false;}
static bool conform(const G&g){ // odd, bipartite, larger part all degree 4
 if(g.n%2==0)return false;int c[32];fill(c,c+32,-1);c[0]=0;vector<int>q{0};for(size_t i=0;i<q.size();i++){int v=q[i];for(int w=0;w<g.n;w++)if(g.has(v,w)){if(c[w]<0){c[w]=1-c[v];q.push_back(w);}else if(c[w]==c[v])return false;}}
 int s=accumulate(c,c+g.n,0);int big=(s==(g.n+1)/2)?1:(g.n-s==(g.n+1)/2?0:-1);if(big<0)return false;for(int i=0;i<g.n;i++)if(c[i]==big&&__builtin_popcount(g.a[i])!=4)return false;return true;}
static int indep(const G&g){int best=0;function<void(u32,int)>f=[&](u32 P,int s){best=max(best,s);if(s+__builtin_popcount(P)<=best)return;while(P&&s+__builtin_popcount(P)>best){int v=__builtin_ctz(P);P&=P-1;f(P&~g.a[v],s+1);}};f((1u<<g.n)-1,0);return best;}
