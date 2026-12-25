// Exhaustive enumeration of 3-connected plane simple graphs with one n-gon and all other faces pentagons,
// with degree surplus sum(deg-3) == S (so p = n+6+2S pentagons).  Usage: pent n S [edge-choice mode]
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> VI;
int n,S,mode; long long nodes=0,raw=0;
struct St{ vector<VI> holes; VI deg; vector<unsigned __int128> adj; vector<VI> faces; int budget; };
set<VI> sols; map<VI,vector<VI>> rep;
// hole b, corners needing C0 edges: p = 6-b+2(C0+s), s = surplus spent there. least s with p>=1:
int smin(const St&t,const VI&h){int b=h.size(),C=0;for(int v:h)C+=max(0,3-t.deg[v]);int p=6-b+2*C;return p>=1?0:(1-p+1)/2;}
bool threeconn(const St&t){int N=t.deg.size();
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){unsigned __int128 one=1,rem=(one<<a)|(one<<b),all=((one<<N)-1)&~rem,seen,fr;
    seen=all&-all;fr=seen;while(fr){int v=0;unsigned long long lo=(unsigned long long)fr;v=lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(fr>>64));fr&=fr-1;
      auto nw=t.adj[v]&all&~seen;seen|=nw;fr|=nw;}
    if(seen!=all)return false;}
  return true;}
VI canon(const St&t){ // canonical code of map rooted at n-gon darts, both orientations
  VI best;int N=t.deg.size();
  for(int o=0;o<2;o++){ vector<VI> F=t.faces;if(o)for(auto&f:F)reverse(f.begin(),f.end());
    map<pair<int,int>,pair<int,int>> at;for(int i=0;i<(int)F.size();i++)for(int j=0;j<(int)F[i].size();j++)at[{F[i][j],F[i][(j+1)%F[i].size()]}]={i,j};
    for(int r=0;r<(int)F[0].size();r++){ VI lab(N,-1),fl(F.size(),0),code;int c=0;vector<pair<int,int>> q;q.push_back({0,r});fl[0]=1;
      for(size_t k=0;k<q.size();k++){auto[i,j]=q[k];auto&f=F[i];int m=f.size();code.push_back(-m);
        for(int x=0;x<m;x++){int v=f[(j+x)%m];if(lab[v]<0)lab[v]=c++;code.push_back(lab[v]);}
        for(int x=0;x<m;x++){int v=f[(j+x)%m],w=f[(j+x+1)%m];auto g=at.at({w,v});if(!fl[g.first]){fl[g.first]=1;q.push_back(g);}}}
      if(best.empty()||code<best)best=code;}}
  return best;}
void rec(const St&t);
// building the pentagon in hole h (rotated so chosen edge is h[0]->h[1]); cur index i, edges used so far
struct Seg{int i,j,k;};
void apply(const St&t,int hi,const VI&h,const vector<Seg>&segs){
  St s=t;int b=h.size();VI face={h[0],h[1]};vector<VI> nh;s.holes.erase(s.holes.begin()+hi);
  for(auto&g:segs){int x=h[g.i],y=h[g.j%b];
    if(g.k==1&&g.j==g.i+1){face.push_back(y);continue;}
    VI hole;for(int a=g.i;a<=g.j;a++)hole.push_back(h[a%b]);
    int prev=x;VI path;
    for(int a=1;a<=g.k;a++){int w; if(a==g.k)w=y; else {w=s.deg.size();s.deg.push_back(0);s.adj.push_back(0);path.push_back(w);}
      if(w==prev||(s.adj[prev]>>w&1))return;
      s.adj[prev]|=(unsigned __int128)1<<w;s.adj[w]|=(unsigned __int128)1<<prev;
      if(s.deg[prev]>=3)s.budget--; s.deg[prev]++; if(s.deg[w]>=3)s.budget--; s.deg[w]++;
      if(s.budget<0)return;
      face.push_back(w);prev=w;}
    for(int a=path.size()-1;a>=0;a--)hole.push_back(path[a]);
    // hole: x=h_i,...,h_j=y, path reversed; closing edge path[0]->x
    nh.push_back(hole);}
  face.pop_back(); // h[0] repeated
  // simple face
  {VI c=face;sort(c.begin(),c.end());for(int a=0;a+1<5;a++)if(c[a]==c[a+1])return;}
  // corners closed: deg>=3 required at vertices with both sides boundary
  // cyclic segment list: edge (0->1) is a boundary segment too
  {vector<Seg> a;a.push_back({0,1,1});for(auto&g:segs)a.push_back(g);int m=a.size();
   auto bd=[&](const Seg&g){return g.k==1&&g.j==g.i+1;};
   for(int q=0;q<m;q++)if(bd(a[q])&&bd(a[(q+1)%m]))if(s.deg[h[a[q].j%b]]<3)return;}
  // 3-connectivity: two faces meet in nothing, a vertex, or an edge
  for(auto&f:s.faces){int c=0,x[2];for(int v:face)for(int w:f)if(v==w){if(c==2)return;x[c++]=v;}
    if(c==2){auto on=[&](const VI&q){int m=q.size();for(int a=0;a<m;a++){int u=q[a],v=q[(a+1)%m];if((u==x[0]&&v==x[1])||(u==x[1]&&v==x[0]))return true;}return false;};
      if(!on(f)||!on(face))return;}}
  s.faces.push_back(face);
  for(auto&q:nh)s.holes.push_back(q);
  int tot=0;for(auto&q:s.holes)tot+=smin(s,q);
  if(tot>s.budget)return;
  rec(s);}
void ext(const St&t,int hi,const VI&h,int i,int left,vector<Seg>&segs,int bud){
  int b=h.size();
  if(i==b){if(left==0)apply(t,hi,h,segs);return;}
  if(left==0)return;
  for(int k=1;k<=left;k++)for(int j=i+1;j<=b;j++){
    if((j==b)!=(k==left))continue;
    int bu=bud;
    if(k==1&&j==i+1){ if(!segs.empty()&&segs.back().k==1&&segs.back().j==segs.back().i+1&&t.deg[h[i]]<3)continue; }
    else { // sound early prune: least surplus forced by the new hole and by the arc's two ends
      int di=t.deg[h[i]],dj=t.deg[h[j%b]],C=k-1+max(0,2-di)+max(0,2-dj);
      for(int a=i+1;a<j;a++)C+=max(0,3-t.deg[h[a]]);
      int p=6-(j-i+k)+2*C; bu-=(di>=3)+(dj>=3)+(p>=1?0:(2-p)/2);
      if(bu<0)continue; }
    segs.push_back({i,j,k});ext(t,hi,h,j,left-k,segs,bu);segs.pop_back();}}
void rec(const St&t){nodes++;
  if(t.holes.empty()){ if(t.budget)return; raw++; if(!threeconn(t))return; VI c=canon(t);if(sols.insert(c).second){rep[c]=t.faces;}return;}
  int bh=-1,be=0,bs=INT_MIN;
  for(int i=0;i<(int)t.holes.size();i++){auto&h=t.holes[i];int b=h.size();
    for(int e=0;e<b;e++){int sc;
      if(mode==1)sc=-(i*1000+e); // naive order
      else {int r=0,l=0;while(r<b&&t.deg[h[(e+1+r)%b]]>=3)r++;while(l<b&&t.deg[h[(e+b-l)%b]]>=3)l++;sc=10*min(r+l,6)-b;}
      if(sc>bs){bs=sc;bh=i;be=e;}}}
  VI h=t.holes[bh];rotate(h.begin(),h.begin()+be,h.end());
  vector<Seg> sg;{int ot=0;for(int i=0;i<(int)t.holes.size();i++)if(i!=bh)ot+=smin(t,t.holes[i]);ext(t,bh,h,1,4,sg,t.budget-ot);}}
int main(int c,char**v){n=atoi(v[1]);S=atoi(v[2]);mode=c>3?atoi(v[3]):0;
  St s;s.budget=S;VI h;for(int i=0;i<n;i++)h.push_back(i);s.holes={h};s.deg.assign(n,2);s.adj.assign(n,0);
  for(int i=0;i<n;i++){s.adj[i]|=(unsigned __int128)1<<((i+1)%n);s.adj[i]|=(unsigned __int128)1<<((i+n-1)%n);}
  VI f=h;reverse(f.begin(),f.end());s.faces={f};
  rec(s);
  printf("n=%d S=%d p=%d nodes=%lld raw=%lld classes=%zu\n",n,S,n+6+2*S,nodes,raw,sols.size());
  for(auto&r:rep){printf("SOL ");for(auto&f:r.second){printf("[");for(size_t a=0;a<f.size();a++)printf(a?",%d":"%d",f[a]);printf("]");}puts("");}}
