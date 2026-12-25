// Exhaustive exploration of the neighbourhood of a root vertex in a cubic graph.
// State: partial graph; vertex v has fr[v] = 3-deg undiscovered edges.
// A state is closed when it certifies a reducible pair (X,D) for every completion.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
#define FOR(v,S) for(U _##v=(S);_##v;_##v&=_##v-1) if(int v=__builtin_ctzll(_##v);1)
int MAXD=6; 
struct St{int n; U N[64]; int fr[64]; int dist[64];};
static inline int pc(U x){return __builtin_popcountll(x);}
// may u,v (distinct) be adjacent in some completion?
static inline bool mayadj(const St&g,int u,int v){return (g.N[u]>>v&1)||(g.fr[u]&&g.fr[v]);}
bool cond(const St&g,U X,U D){
  U V=(1ull<<g.n)-1, R=V&~X;
  // (2) 4-cycles x-s-w-t, x in X\D, s in D, w,t not in X, N(w)&D==N(x)&D
  FOR(x,X&~D){ U T=g.N[x]&~X; if(!T)continue; U P=g.N[x]&D; int s=__builtin_ctzll(P);
    FOR(w,g.N[s]&~X) if((g.N[w]&D)==P) FOR(t,T) if(t!=w&&mayadj(g,w,t))return false; }
  // (3)
  U B=0; FOR(x,X)B|=g.N[x]; B&=R; // vertices losing an edge
  int l[64];
  FOR(v,B){l[v]=pc(g.N[v]&X); if(l[v]==3)return false;}
  FOR(u,B)FOR(v,B)if(v>u&&l[u]==l[v]){
    // open twins of degree 3-l in G-X
    if(!(g.N[u]>>v&1)){
      U a=g.N[u]&R,b=g.N[v]&R; U p=a&~b,q=b&~a; bool can=pc(p)<=g.fr[v]&&pc(q)<=g.fr[u];
      FOR(z,p)if(!g.fr[z])can=false; FOR(z,q)if(!g.fr[z])can=false;
      if(can)return false; }
    // K3 component
    if(l[u]==1&&mayadj(g,u,v))FOR(w,B)if(w>v&&l[w]==1&&mayadj(g,u,w)&&mayadj(g,v,w)){
      // each of the three has exactly two edges inside R; known ones must stay inside {u,v,w}
      U T=1ull<<u|1ull<<v|1ull<<w;
      if(!((g.N[u]|g.N[v]|g.N[w])&R&~T))return false; }
  }
  return true;}
U bX,bD;
bool chooseY(const St&g,U D,int d,vector<int>&c,size_t i,U Y,int cnt){
  if(cnt>=d+1 && cond(g,D|Y,D)){bX=D|Y;bD=D;return true;}
  if(cnt+(int)(c.size()-i)<d+1) return false;
  for(size_t j=i;j<c.size();j++){int y=c[j];bool ok=true;FOR(z,Y)if((g.N[z]&D)==(g.N[y]&D)){ok=false;break;}
    if(ok&&chooseY(g,D,d,c,j+1,Y|1ull<<y,cnt+1))return true;}
  return false;}
bool tryD(const St&g,U E,U D,int d,int want,U cand,U banned){
  if(d==want){vector<int>c;U ND=0;FOR(v,D)ND|=g.N[v];FOR(v,ND&E&~D)c.push_back(v);
    if((int)c.size()<d+1)return false; return chooseY(g,D,d,c,0,0,0);}
  U c=cand&~banned; 
  FOR(v,c){U n2=g.N[v];FOR(w,g.N[v])n2|=g.N[w];
    if(tryD(g,E,D|1ull<<v,d+1,want,(cand|(n2&E))&~(D|1ull<<v),banned|1ull<<v))return true; banned|=1ull<<v;}
  return false;}
bool reducible(const St&g){U E=0;for(int v=0;v<g.n;v++)if(!g.fr[v])E|=1ull<<v;
  for(int k=2;k<=MAXD;k++){U ban=0;FOR(v,E){U n2=g.N[v];FOR(w,g.N[v])n2|=g.N[w];
    if(tryD(g,E,1ull<<v,1,k,n2&E&~(1ull<<v),ban|1ull<<v))return true;ban|=1ull<<v;}}
  return false;}
map<int,long>red; map<int,set<vector<U>>> closedG; long nodes=0; int maxdist=0,maxn=0,maxX=0;
unordered_set<string> memo; long hits=0;
// canonical form of a rooted partial graph by BFS-order minimisation over neighbour orders is costly;
// use an exact form: minimum over all DFS/BFS numberings from the root (root has <=6 orders, etc.)
string best; 
void canon(const St&g){ // iterative refinement BFS code with branching
  // frontier list of partial codes
  struct C{vector<int> ord;U used;string code;}; vector<C> cur{{{0},1ull,""}};
  for(int i=0;i<g.n;i++){vector<C> nx;string mn;bool have=false;
    for(auto&c:cur){int v=c.ord[i];string pre;vector<int>nw;
      vector<int>pos(g.n,-1);for(size_t k=0;k<c.ord.size();k++)pos[c.ord[k]]=k;
      vector<int>o;FOR(w,g.N[v]){if(pos[w]>=0)o.push_back(pos[w]);else nw.push_back(w);}
      sort(o.begin(),o.end());for(int x:o)pre+=char('0'+x);pre+=char('a'+nw.size());pre+=char('A'+g.fr[v]);
      if(have&&pre>mn)continue; if(!have||pre<mn){mn=pre;have=true;nx.clear();}
      sort(nw.begin(),nw.end());do{C d=c;for(int w:nw)d.ord.push_back(w);d.code+=pre;nx.push_back(d);}while(next_permutation(nw.begin(),nw.end()));}
    cur.swap(nx);}
  best=cur[0].code;}
int LIM=40; int TF=0; // TF=1: only twin-free graphs are explored
bool twins(const St&g){for(int v=0;v<g.n;v++)if(!g.fr[v])for(int u=0;u<v;u++)if(!g.fr[u]&&(g.N[u]==g.N[v]||(g.N[u]|1ull<<u)==(g.N[v]|1ull<<v)))return true;return false;}
void go(St g){
  if(TF&&twins(g))return;
  nodes++; maxn=max(maxn,g.n);
  canon(g); if(!memo.insert(best).second){hits++;return;}
  if(nodes%20000==0){fprintf(stderr,"nodes %ld n=%d\n",nodes,g.n);}
  if(reducible(g)){red[pc(bD)*100+pc(bX)]++;FOR(v,bX)maxdist=max(maxdist,g.dist[v]);maxX=max(maxX,pc(bX));return;}
  // pick vertex with a free edge, closest to root, then smallest number
  int v=-1;for(int i=0;i<g.n;i++)if(g.fr[i]&&(v<0||g.dist[i]<g.dist[v]))v=i;
  if(v<0){vector<U>a(g.N,g.N+g.n);closedG[g.n].insert(a);return;}
  if(g.n>=LIM){printf("LIMIT reached\n");exit(1);}
  for(int w=0;w<g.n;w++)if(w!=v&&g.fr[w]&&!(g.N[v]>>w&1)){St h=g;h.N[v]|=1ull<<w;h.N[w]|=1ull<<v;h.fr[v]--;h.fr[w]--;h.dist[w]=min(h.dist[w],h.dist[v]+1);go(h);}
  St h=g;int w=h.n++;h.N[w]=1ull<<v;h.fr[w]=2;h.dist[w]=h.dist[v]+1;h.N[v]|=1ull<<w;h.fr[v]--;go(h);
}
int main(int c,char**a){ if(c>1)MAXD=atoi(a[1]); if(c>2)TF=atoi(a[2]);
  St g;memset(&g,0,sizeof g);g.n=1;g.fr[0]=3;go(g);
  printf("nodes %ld memohits %ld maxorder %d maxdist of X from root %d max|X| %d\n",nodes,hits,maxn,maxdist,maxX);
  for(auto&p:red)printf("  |D|=%d |X|=%d : %ld leaves\n",p.first/100,p.first%100,p.second);
  for(auto&p:closedG)for(auto&N:p.second){int n=p.first;string s(1,char(63+n));int b=0,x=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){x=x*2+(N[i]>>j&1);if(++b==6){s+=char(63+x);b=x=0;}}if(b)s+=char(63+(x<<(6-b)));
    printf("closed %d %s\n",n,s.c_str());}
}
