// Independent check of the statement and of each proof step, over all indecomposable 1324-avoiders of length m.
#include <bits/stdc++.h>
using namespace std;
#define REQ(c) do{ if(!(c)){printf("FAIL line %d m=%d:",__LINE__,m);for(int i=0;i<m;i++)printf(" %d",p[i]);puts("");exit(1);} }while(0)
int m,p[16]; bool used[17];
long long N,nDom,nTri,two,sharp;
bool has1324(int n){ // new last entry p[n-1] playing the role of 4
  int d=n-1; for(int c=2;c<d;c++)for(int b=1;b<c;b++)if(p[c]<p[b]&&p[b]<p[d])for(int a=0;a<b;a++)if(p[a]<p[c])return true; return false;}
void leaf(){
  N++; unsigned adj[16]={0},sw[16]={0},ne[16]={0}; vector<pair<int,int>>E; unsigned all=(1u<<m)-1;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){ if(p[i]>p[j]){adj[i]|=1u<<j;adj[j]|=1u<<i;E.push_back({i,j});} else {sw[j]|=1u<<i;ne[i]|=1u<<j;} }
  int g=(int)E.size()-(m-1); REQ(g>=0);
  unsigned s=1; for(int k=0;k<m;k++)for(int i=0;i<m;i++)if(s>>i&1)s|=adj[i]; REQ(s==all); // connected
  auto missed=[&](unsigned T){int c=0;for(auto&e:E)c+=!((T>>e.first&1)||(T>>e.second&1));return c;};
  auto dominated=[&](unsigned T){unsigned r=T;for(int i=0;i<m;i++)if(T>>i&1)r|=adj[i];return r;};
  bool dom=false; unsigned lowV=0,highV=0;
  for(auto&e:E){int x=e.first,y=e.second; unsigned L=sw[x]&sw[y],H=ne[x]&ne[y],u=all&~dominated(1u<<x|1u<<y);
    REQ(u==(L|H)); REQ(!(L&&H)); // step 1
    if(L)lowV|=1u<<x|1u<<y; if(H)highV|=1u<<x|1u<<y;
    if(!L&&!H){dom=true;REQ(missed(1u<<x|1u<<y)<=g);} }
  bool tri=false;
  for(int y=0;y<m;y++)for(int x=0;x<m;x++)if((adj[y]>>x&1)&&(sw[x]&sw[y]))for(int w=0;w<m;w++)if((adj[y]>>w&1)&&(ne[w]&ne[y])){
    REQ(x!=w); unsigned T=1u<<x|1u<<y|1u<<w; REQ(dominated(T)==all); REQ(missed(T)<=g); tri=true; } // steps 2,4
  if(m>=2)REQ(dom||tri); if(dom)nDom++;else if(tri)nTri++;
  // direct brute force, independent of the proof
  int b2=1e9,b3=1e9; for(int i=0;i<m;i++)for(int j=i;j<m;j++){b2=min(b2,missed(1u<<i|1u<<j));for(int k=j;k<m;k++)b3=min(b3,missed(1u<<i|1u<<j|1u<<k));}
  REQ(b3<=g); two+=b2>g; sharp+=b3==g;
}
void rec(int n,int mx){ if(n==m){leaf();return;}
  for(int v=1;v<=m;v++)if(!used[v]){ int M=max(mx,v); if(n+1<m&&M==n+1)continue; p[n]=v; if(has1324(n+1))continue; used[v]=1;rec(n+1,M);used[v]=0; } }
int main(int c,char**v){int K=atoi(v[1]);for(m=1;m<=K;m++){N=nDom=nTri=two=sharp=0;rec(0,0);
 printf("m=%d avoiders=%lld dominating_inversion=%lld only_triple=%lld two_insufficient=%lld best3_equals_gamma=%lld\n",m,N,nDom,nTri,two,sharp);fflush(stdout);}}
