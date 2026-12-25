// Independent check for the review of solution.lean. Reads graph6 (n<=16) on stdin.
// D: dominating sets counted from the definition (n<=10). W: failures. A(v),B(v): from the union of power sets.
// Checks: (1) D(G)+D(G') <= bound; (2) D+W = 2^(n+1); (3) W(G)>=W(G-v)+A+B for all v (n<=8);
// (4) list of graphs with no good vertex; (5) the all-v claims for m-regular (m>=4) and (m+1)-regular (m>=2), n=2m+1;
// (6) lemma alpha at every vertex, n=2m+1.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; typedef long long ll;
int n; 
ll below(const vector<u>&g,u U,u nbrs,u drop){ // # sets inside some g[x]&U&~drop, x in nbrs
  static vector<char> m; m.assign(1u<<n,0); ll c=0;
  for(u t=nbrs;t;t&=t-1){u X=g[__builtin_ctz(t)]&U&~drop;for(u S=X;;S=(S-1)&X){if(!m[S]){m[S]=1;c++;}if(!S)break;}}
  return c;}
ll dom(const vector<u>&g){ll c=0;for(u S=0;S<(1u<<n);S++){bool ok=true;for(int v=0;v<n&&ok;v++)ok=(S>>v&1)||(g[v]&S);c+=ok;}return c;}
int main(){string s;ll tot=0,bad=0,eq=0,nogood=0,err=0,c5=0,c6=0;
 while(cin>>s){n=s[0]-63;vector<u>g(n,0),h(n,0);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  u F=(1u<<n)-1;for(int i=0;i<n;i++)h[i]=F&~g[i]&~(1u<<i);
  int a=n/2,b=(n+1)/2,m=n/2;ll bound=2*((1ll<<a)-1)*((1ll<<b)-1)+2;ll W=below(g,F,F,0)+below(h,F,F,0);
  ll D=(2ll<<n)-W; if(n<=10){ll d=dom(g)+dom(h);if(d!=D)err++;D=d;} tot++;if(D>bound)bad++;if(D==bound)eq++;
  ll need=n%2?(2ll<<m):(1ll<<m);bool good=false;vector<int>d(n);for(int v=0;v<n;v++)d[v]=__builtin_popcount(g[v]);
  bool rm=true,rm1=true;for(int x:d){rm&=x==m;rm1&=x==m+1;}
  for(int v=0;v<n;v++){ll A=below(g,F,g[v],1u<<v),B=below(h,F,h[v],1u<<v);bool gv=A+B>=need;good|=gv;
   if(n<=8){u U=F&~(1u<<v);if(W<below(g,U,U,0)+below(h,U,U,0)+A+B)err++;}
   if(n%2){ if(rm&&m>=4){ll q=1ll<<(m-2);c5++;if(!(A>=4*q||(A>=3*q&&B>=5*q)))err++;if(!gv)err++;}
    if(rm1&&m>=2){c5++;if(!gv)err++;}
    bool two=false,low=false;for(int p=0;p<n;p++)for(int r=0;r<p;r++)if((g[v]>>p&1)&&(g[v]>>r&1)&&d[p]==m+1&&d[r]==m+1&&g[p]!=g[r])two=true;
    for(int y=0;y<n;y++)if((h[v]>>y&1)&&d[y]==m)low=true;
    if(two&&low){c6++;if(!gv)err++;}}}
  if(!good){nogood++;if(tot<4000000)printf("  no good vertex: %s n=%d degs",s.c_str(),n),sort(d.begin(),d.end()),[&]{for(int x:d)printf(" %d",x);}(),printf(" slack %lld\n",bound-D);}
 }
 printf("graphs %lld violations %lld equality %lld nogood %lld errors %lld regular-vertex checks %lld alpha checks %lld\n",tot,bad,eq,nogood,err,c5,c6);}
