// Reads graph6 (connected graphs, n<=12). Verifies pi^c(G) <= K = ceil(2n/3):
// first by the Roman bound (Corollary 6 of the paper), else by exhaustive game search.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int n,adj[16]; unordered_map<U,bool> memo;
static inline int at(U c,int v){return (c>>(4*v))&15;}
bool win(U c,int v);
bool good(U c,int v){ // robber at v to move against configuration c
  if(at(c,v))return true;
  for(int w=0;w<n;w++)if(((adj[v]>>w)&1||w==v)&&!at(c,w)&&!win(c,w))return false;
  return true;}
// enumerate cop turns: each cop moves at most once, u=current source, w=next target
bool rec(U orig,U cur,int u,int w,int left,int v,bool moved){
  if(u==n)return moved&&good(cur,v);
  if(left<2||w==n){int nu=u+1;return rec(orig,cur,nu,0,nu<n?at(orig,nu):0,v,moved);}
  if(rec(orig,cur,u,w+1,left,v,moved))return true;
  if((adj[u]>>w)&1) return rec(orig,cur-(2ULL<<(4*u))+(1ULL<<(4*w)),u,w,left-2,v,true);
  return false;}
bool win(U c,int v){
  if(at(c,v))return true;
  for(int w=0;w<n;w++)if((adj[v]>>w)&1&&at(c,w)>=2)return true;
  U k=c|((U)v<<60);auto it=memo.find(k);if(it!=memo.end())return it->second;
  bool r=rec(c,c,0,0,at(c,0),v,false);memo[k]=r;return r;}
bool place(U c,int v,int left){
  if(v==n-1){c|=(U)left<<(4*v);for(int x=0;x<n;x++)if(!win(c,x))return false;return true;}
  for(int k=0;k<=left;k++)if(place(c|((U)k<<(4*v)),v+1,left-k))return true;
  return false;}
int main(){string s;long tot=0,hard=0,bad=0;
 while(cin>>s){n=s[0]-63;memset(adj,0,sizeof adj);int b=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((s[1+b/6]-63)>>(5-b%6)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
  int K=(2*n+2)/3,g=99;
  for(int S=0;S<1<<n;S++){int N=S;for(int v=0;v<n;v++)if(S>>v&1)N|=adj[v];
   g=min(g,2*__builtin_popcount(S)+n-__builtin_popcount(N));}
  tot++;if(g<=K)continue;hard++;memo.clear();
  if(!place(0,0,K)){bad++;cout<<"EXCEEDS "<<s<<"\n";}}
 cout<<"graphs "<<tot<<" gammaR>ceil(2n/3): "<<hard<<" of these pi^c>ceil(2n/3): "<<bad<<endl;}
