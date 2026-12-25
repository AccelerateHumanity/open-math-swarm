// Emin[L] = min over 2-colourings g of L consecutive levels of (red+blue best library lattice) - L.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
struct P{u32 rev;int N,l;};vector<P> pc; // rev: bit i = level (top - i)
int Emin[200],L,E;long nodes;int b[2][200];int g[200];
static inline int ext(int c,int t,u32 S){ // colour c at level t; S: bit i= level t-i has colour c
  int nb=(t?b[c][t-1]:0)+1;
  for(auto&p:pc){if(p.l>t)break; if(!(p.rev&~S)){int v=p.N+(t>p.l?b[c][t-p.l-1]:0);if(v>nb)nb=v;}}return nb;}
bool dfs(int t,u32 R,u32 B){
  if(t==L)return true;nodes++;
  for(int c=0;c<2;c++){if(t==0&&c)break;
    u32 r=(R<<1)|(c==0),bb=(B<<1)|(c==1);
    int v=ext(c,t,c?bb:r);b[c][t]=v;b[1-c][t]=t?b[1-c][t-1]:0;
    int ex=b[0][t]+b[1][t]-(t+1);
    if(ex+Emin[L-t-1]<=E){g[t]=c;if(dfs(t+1,r,bb))return true;}}
  return false;}
int main(int a,char**v){ifstream f(v[1]);double lim=atof(v[2]);string s;while(getline(f,s)){stringstream q(s);int l,N;u32 m;q>>l>>m>>N;u32 r=0;for(int i=0;i<=l;i++)if(m>>i&1)r|=1u<<(l-i);pc.push_back({r,N,l});}
  stable_sort(pc.begin(),pc.end(),[](const P&x,const P&y){return x.l<y.l;});
  Emin[0]=0;auto t0=clock();
  for(L=1;L<190;L++){E=Emin[L-1];for(int j=1;j<L;j++)E=max(E,Emin[j]+Emin[L-j]);nodes=0;
    while(!dfs(0,0,0))E++;Emin[L]=E;double t=(double)(clock()-t0)/CLOCKS_PER_SEC;
    printf("L=%d excess=%d ratio=%.5f nodes=%ld t=%.0f ",L,E,1+(double)E/L,nodes,t);for(int i=0;i<L;i++)putchar(g[i]?'B':'R');puts("");fflush(stdout);if(t>lim)break;}}
