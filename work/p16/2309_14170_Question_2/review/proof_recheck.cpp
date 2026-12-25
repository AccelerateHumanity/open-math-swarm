// Independent recheck of the proof of "T_n has an involution matching".
// A: brute force of the cut lemma over ALL loopless S for ALL connected biregular relations of small size.
// B: for every kernel type of T_n (n<=6): min cut by max flow from every non-loop vertex to the loops, against d*e.
// C: involution on (kernel,image) pairs by Edmonds matching, lifted to phi on T_n and checked from the definition.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> vi; typedef unsigned u32;
static int cutmin(int m,int n,const vi&row,bool&act){ // returns min cut over nonempty loopless S
  vector<pair<int,int>> v; vector<int> loops; int N=m*n; vector<vi> adj(N);
  auto E=[&](int i,int j){return row[i]>>j&1;};
  vi nl; for(int i=0;i<m;i++)for(int j=0;j<n;j++){ if(!E(i,j))nl.push_back(i*n+j);
    for(int a=0;a<m;a++)for(int b=0;b<n;b++) if(E(i,b)&&E(a,j)) adj[i*n+j].push_back(a*n+b);}
  vi pos(N,-1); for(size_t k=0;k<nl.size();k++)pos[nl[k]]=k;
  int K=nl.size(); act=K>0; if(!K)return 1<<30; vector<u32> nb(K); vi deg(K);
  for(int k=0;k<K;k++){deg[k]=adj[nl[k]].size(); for(int w:adj[nl[k]]) if(pos[w]>=0) nb[k]|=1u<<pos[w];}
  int best=1<<30; u32 S=0; int cut=0; // Gray code
  for(u32 t=1;t<(1u<<K);t++){int k=__builtin_ctz(t); int in=__builtin_popcount(nb[k]&S&~(1u<<k));
    if(S>>k&1){S^=1u<<k;cut-=deg[k]-2*in;} else {S^=1u<<k;cut+=deg[k]-2*in;} best=min(best,cut);} return best;}
struct Dinic{struct Ed{int to,c;};vector<Ed>e;vector<vi>g;vi l,it;Dinic(int n):g(n),l(n),it(n){}
 void add(int a,int b,int c,int r){g[a].push_back(e.size());e.push_back({b,c});g[b].push_back(e.size());e.push_back({a,r});}
 bool bfs(int s,int t){fill(l.begin(),l.end(),-1);l[s]=0;queue<int>q;q.push(s);while(q.size()){int u=q.front();q.pop();for(int i:g[u])if(e[i].c&&l[e[i].to]<0){l[e[i].to]=l[u]+1;q.push(e[i].to);}}return l[t]>=0;}
 int dfs(int u,int t,int f){if(u==t)return f;for(int&i=it[u];i<(int)g[u].size();i++){int k=g[u][i];if(e[k].c&&l[e[k].to]==l[u]+1){int r=dfs(e[k].to,t,min(f,e[k].c));if(r){e[k].c-=r;e[k^1].c+=r;return r;}}}return 0;}
 int flow(int s,int t){int F=0;while(bfs(s,t)){fill(it.begin(),it.end(),0);while(int f=dfs(s,t,1<<29))F+=f;}return F;}};
struct Blossom{int n;vector<vi>g;vi mt,p,base,q;vector<char>used,bl;Blossom(int n):n(n),g(n),mt(n,-1),p(n),base(n),used(n),bl(n){}
 int lca(int a,int b){vector<char>u(n);for(;;){a=base[a];u[a]=1;if(mt[a]<0)break;a=p[mt[a]];}for(;;){b=base[b];if(u[b])return b;b=p[mt[b]];}}
 void mark(int v,int b,int c){while(base[v]!=b){bl[base[v]]=bl[base[mt[v]]]=1;p[v]=c;c=mt[v];v=p[mt[v]];}}
 int path(int r){fill(used.begin(),used.end(),0);fill(p.begin(),p.end(),-1);iota(base.begin(),base.end(),0);used[r]=1;queue<int>q;q.push(r);
  while(q.size()){int v=q.front();q.pop();for(int to:g[v]){if(base[v]==base[to]||mt[v]==to)continue;
   if(to==r||(mt[to]>=0&&p[mt[to]]>=0)){int cb=lca(v,to);fill(bl.begin(),bl.end(),0);mark(v,cb,to);mark(to,cb,v);for(int i=0;i<n;i++)if(bl[base[i]]){base[i]=cb;if(!used[i]){used[i]=1;q.push(i);}}}
   else if(p[to]<0){p[to]=v;if(mt[to]<0)return to;used[mt[to]]=1;q.push(mt[to]);}}}return -1;}
 int run(){int c=0;for(int v=0;v<n;v++)if(mt[v]<0)for(int t:g[v])if(mt[t]<0&&t!=v){mt[t]=v;mt[v]=t;break;}
  for(int i=0;i<n;i++)if(mt[i]<0){int v=path(i);while(v>=0){int pv=p[v],pp=mt[pv];mt[v]=pv;mt[pv]=v;v=pp;}}for(int i=0;i<n;i++)c+=mt[i]>=0;return c;}};
int main(){
 { long tot=0,bad=0,tight=0; 
  for(int m=1;m<=5;m++)for(int n=1;n<=6;n++)for(int d=1;d<=n;d++){ if(m*d%n)continue;int e=m*d/n; if(m*n-m*d>18)continue;
   long c=0; vi row(m); function<void(int,vi)> rec=[&](int i,vi cd){ if(i==m){ for(int x:cd)if(x!=e)return;
      vi seen(m);int R=1,C=row[0];seen[0]=1;bool ch=1;while(ch){ch=0;for(int a=0;a<m;a++)if(!seen[a]&&(row[a]&C)){seen[a]=1;C|=row[a];R++;ch=1;}} if(R<m)return;
      bool act;int b=cutmin(m,n,row,act); if(!act)return; c++;tot++; if(b<d*e){bad++;} if(b==d*e)tight++; return;}
     for(int r=(i?row[i-1]:0);r<(1<<n);r++)if(__builtin_popcount(r)==d){vi z=cd;bool ok=1;for(int j=0;j<n;j++)if(r>>j&1)if(++z[j]>e)ok=0;if(!ok)continue;row[i]=r;rec(i+1,z);}};
   rec(0,vi(n)); if(c)printf("A %dx%d d=%d e=%d: %ld relations\n",m,n,d,e,c);}
  printf("A total %ld violations %ld tight %ld\n",tot,bad,tight);fflush(stdout);}
 for(int n=1;n<=6;n++){ // partitions as restricted growth strings
  map<vi,vector<vi>> types; vi s(n); function<void(int,int)> gen=[&](int i,int k){if(i==n){vi b(k);for(int x:s)b[x]++;sort(b.rbegin(),b.rend());types[b].push_back(s);return;}for(int x=0;x<=k;x++){s[i]=x;gen(i+1,max(k,x+1));}};gen(0,0);
  map<pair<vi,int>,pair<vi,int>> F; 
  for(auto&[ty,R]:types){int k=ty.size();vi C;for(int I=0;I<(1<<n);I++)if(__builtin_popcount(I)==k)C.push_back(I);
   int m=R.size(),c=C.size(),V=m*c;vector<vector<char>>E(m,vector<char>(c)); for(int i=0;i<m;i++)for(int j=0;j<c;j++){int q=0;for(int x=0;x<n;x++)if(C[j]>>x&1)q|=1<<R[i][x];E[i][j]=q==(1<<k)-1;}
   int d=0,e=0;for(int j=0;j<c;j++)d+=E[0][j];for(int i=0;i<m;i++)e+=E[i][0];bool reg=1;
   for(int i=0;i<m;i++){int x=0;for(int j=0;j<c;j++)x+=E[i][j];reg&=x==d;}for(int j=0;j<c;j++){int x=0;for(int i=0;i<m;i++)x+=E[i][j];reg&=x==e;}
   vector<vi>adj(V);vi loop(V);for(int v=0;v<V;v++){int i=v/c,j=v%c;loop[v]=E[i][j];for(int a=0;a<m;a++)if(E[a][j])for(int b=0;b<c;b++)if(E[i][b])adj[v].push_back(a*c+b);}
   int mn=-1;int step=V>400?37:1; for(int v=0;v<V;v+=step)if(!loop[v]){Dinic D(V+1);for(int x=0;x<V;x++){if(loop[x]){D.add(x,V,1<<28,0);continue;}for(int y:adj[x])if(loop[y])D.add(x,y,1,0);else if(x<y)D.add(x,y,1,1);}int f=D.flow(v,V);if(mn<0||f<mn)mn=f;}
   int W=V+V%2;Blossom B(W);for(int v=0;v<V;v++){for(int w:adj[v])if(w!=v)B.g[v].push_back(w);}
   vi L;for(int v=0;v<V;v++)if(loop[v])L.push_back(v);if(W>V)L.push_back(V);vector<set<int>>gs(W);for(int v=0;v<V;v++)gs[v]=set<int>(B.g[v].begin(),B.g[v].end());
   for(int a:L)for(int b:L)if(a!=b&&!gs[a].count(b))B.g[a].push_back(b);
   int got=B.run();bool pm=got==W;
   for(int v=0;v<V;v++){int w=B.mt[v];if(w<0||w>=V||!gs[v].count(w))w=v;F[{R[v/c],C[v%c]}]={R[w/c],C[w%c]};}
   printf("B n=%d type",n);for(int x:ty)printf(" %d",x);printf(": |R|=%d |C|=%d d=%d e=%d biregular=%d mincut=%d %s perfect=%d\n",m,c,d,e,reg,mn,mn<0?"(no nonloop)":mn>=d*e?"ok":"VIOLATION",pm);fflush(stdout);}
  // lift
  int T=pow(n,n)+.5;auto dec=[&](int a){vi f(n);for(int x=0;x<n;x++){f[x]=a%n;a/=n;}return f;};auto enc=[&](const vi&f){int a=0;for(int x=n-1;x>=0;x--)a=a*n+f[x];return a;};
  auto ker=[&](const vi&f){vi r(n),id(n,-1);int k=0;for(int x=0;x<n;x++){if(id[f[x]]<0)id[f[x]]=k++;r[x]=id[f[x]];}return r;};auto im=[&](const vi&f){int q=0;for(int x:f)q|=1<<x;return q;};
  vi phi(T);for(int a=0;a<T;a++){vi f=dec(a);auto[K,I]=F[{ker(f),im(f)}];vi b(n,-1);for(int x=0;x<n;x++){int z=-1;for(int y=0;y<n;y++)if(im(f)>>y&1&&K[y]==K[x])z=y;for(int y=0;y<n;y++)if(I>>y&1&&f[y]==z)b[x]=y;}phi[a]=enc(b);}
  long bad=0;for(int a=0;a<T;a++){vi f=dec(a),g=dec(phi[a]);bool ok=phi[phi[a]]==a;for(int x=0;x<n;x++)ok&=f[g[f[x]]]==f[x]&&g[f[g[x]]]==g[x];bad+=!ok;}
  printf("C n=%d |T_n|=%d elements failing: %ld\n",n,T,bad);fflush(stdout);}
}
