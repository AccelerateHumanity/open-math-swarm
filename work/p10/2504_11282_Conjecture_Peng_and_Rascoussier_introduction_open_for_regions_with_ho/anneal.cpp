// Frontier DP over pseudotours (2-factors) of P=2S.
// Prints for each S: min of t+2s over turn-even / non-turn-even pseudotours, and min t over regular / irregular tours.
// usage: phi_dp exhaustive h w  |  phi_dp random h w count seed density
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const int INF=1e9;
struct HM{ // key-> value[2]
  unordered_map<u64,array<int,2>> m; };
int H,W; vector<vector<int>> S;
// frontier: W2+1 slots, 2 bits: 0 none,1 '(',2 ')'
static inline int g(u64 k,int i){return (k>>(2*i))&3;}
static inline u64 st(u64 k,int i,int v){return (k&~(3ULL<<(2*i)))|((u64)v<<(2*i));}
// single=1: only single cycle. returns {even, odd}
array<int,2> solve(int single){ // flag = some hole is enclosed (odd winding)
  int h=2*H,w=2*W; auto in=[&](int y,int x){return y>=0&&x>=0&&y<h&&x<w&&S[y/2][x/2];};
  int ly=-1,lx=-1; for(int y=0;y<h;y++)for(int x=0;x<w;x++)if(in(y,x))ly=y,lx=x;
  unordered_map<u64,array<int,2>> cur,nx; cur[0]={0,INF}; array<int,2> ans={INF,INF};
  auto add=[&](u64 k,array<int,2> v,int c,int odd){ auto it=nx.find(k); if(it==nx.end())it=nx.emplace(k,array<int,2>{INF,INF}).first;
    if(odd){int b=min(v[0],v[1]); if(b<INF) it->second[1]=min(it->second[1],b+c);}
    else for(int i=0;i<2;i++) if(v[i]<INF) it->second[i]=min(it->second[i],v[i]+c);};
  for(int y=0;y<h;y++){ // shift
    if(y){nx.clear(); for(auto&p:cur) nx[p.first<<2]=p.second; swap(cur,nx);}
    if(y){ nx.clear(); for(auto&p:cur){ bool o=false; int par=0; for(int x=0;x<w;x++){ // slots x+1 = up plug of column x
        if((par&1)&&!in(y,x)) o=true; if(g(p.first,x+1))par++; }
        array<int,2> v=p.second; if(o){v[1]=min(v[0],v[1]);v[0]=INF;} nx[p.first]=v;} swap(cur,nx);}
    for(int x=0;x<w;x++){ nx.clear(); nx.reserve(cur.size()*2);
      // slot x = left plug, slot x+1 = up plug ; after: slot x = down, slot x+1 = right
      bool I=in(y,x),R=in(y,x+1),D=in(y+1,x);
      // corner points of cell: (y,x),(y,x+1),(y+1,x),(y+1,x+1). turn left-up or right-down: diagonal through (y,x),(y+1,x+1): parity x+y
      int p1=0,p2=0;
      for(auto&kv:cur){u64 k=kv.first; auto v=kv.second; int a=g(k,x),b=g(k,x+1);
        if(!I){ if(!a&&!b) add(k,v,0,0); continue;}
        u64 z=st(st(k,x,0),x+1,0);
        if(!a&&!b){ if(R&&D) add(st(st(z,x,1),x+1,2),v,1,p1);}
        else if(!a||!b){int c=a?a:b; // left or up only
          if(D) add(st(z,x,c),v,a?1:0,a?p2:0);
          if(R) add(st(z,x+1,c),v,a?0:1,a?0:p2);
        } else { u64 q=z;
          if(a==1&&b==1){int d=0;for(int i=x+2;i<=w;i++){int c=g(k,i); if(c==1)d++; else if(c==2){if(!d){q=st(q,i,1);break;}d--;}} add(q,v,1,p1);}
          else if(a==2&&b==2){int d=0;for(int i=x-1;i>=0;i--){int c=g(k,i); if(c==2)d++; else if(c==1){if(!d){q=st(q,i,2);break;}d--;}} add(q,v,1,p1);}
          else if(a==2&&b==1) add(q,v,1,p1);
          else { if(!single) add(q,v,3,p1);
                 else if(y==ly&&x==lx&&z==0){int c=min(v[0],v[1]); if(p1){if(c<INF)ans[1]=min(ans[1],c+1);} else for(int i=0;i<2;i++)if(v[i]<INF)ans[i]=min(ans[i],v[i]+1);} }
        }}
      swap(cur,nx); if(single&&y==ly&&x==lx) return ans;
    }}
  if(cur.count(0)) ans=cur[0]; return ans;}
bool conn(bool&hole){ int n=0,sy=0,sx=0; for(int y=0;y<H;y++)for(int x=0;x<W;x++)if(S[y][x])n++,sy=y,sx=x; if(!n)return false;
  auto T=S; vector<pair<int,int>> q={{sy,sx}};T[sy][sx]=0;int c=0; while(q.size()){auto[y,x]=q.back();q.pop_back();c++; int dy[]={0,0,1,-1},dx[]={1,-1,0,0};for(int d=0;d<4;d++){int a=y+dy[d],b=x+dx[d];if(a>=0&&b>=0&&a<H&&b<W&&T[a][b]){T[a][b]=0;q.push_back({a,b});}}}
  if(c!=n)return false; // holes via 8-connected complement padded
  vector<vector<int>> O(H+2,vector<int>(W+2,1));for(int y=0;y<H;y++)for(int x=0;x<W;x++)if(S[y][x])O[y+1][x+1]=0;
  q={{0,0}};O[0][0]=0; while(q.size()){auto[y,x]=q.back();q.pop_back();for(int i=-1;i<2;i++)for(int j=-1;j<2;j++){int a=y+i,b=x+j;if(a>=0&&b>=0&&a<H+2&&b<W+2&&O[a][b]){O[a][b]=0;q.push_back({a,b});}}}
  hole=false;for(auto&r:O)for(int v:r)if(v)hole=true; return true;}
map<int,long> gp,gt; long bad=0;
void go(){auto a=solve(0),b=solve(1); int d1=a[1]>=INF?999:a[1]-a[0], d2=b[1]>=INF?999:b[1]-b[0]; static int best=99;  if(d1<=best){best=d1;printf("gap %d\n",d1);for(auto&r:S){for(int v:r)putchar(v?'#':'.');puts("");}} gp[d1]++;gt[d2]++; 
  if(d1<=0||d2<=0){bad++; if(bad<20){printf("phi e%d o%d tour e%d o%d\n",a[0],a[1],b[0],b[1]);for(auto&r:S){for(int v:r)putchar(v?'#':'.');puts("");}fflush(stdout);}}}

// anneal: H W seed iters
int main(int c,char**v){H=atoi(v[1]);W=atoi(v[2]);mt19937 r(atoi(v[3]));int N=atoi(v[4]);bool h;
 S.assign(H,vector<int>(W)); do{for(auto&q:S)for(int&x:q)x=r()%100<80;}while(!conn(h)||!h);
 auto f=[&]{auto a=solve(0);return a[1]-a[0];}; int cur=f(),best=cur; 
 for(int i=0;i<N;i++){auto o=S;int k=1+r()%3; if(r()%4==0){ /* copy row block */ int a=r()%H,b=r()%H; S[a]=S[b];} else while(k--){int y=r()%H,x=r()%W;S[y][x]^=1;}
  if(!conn(h)||!h){S=o;continue;} int n=f(); double T=1.5*(1-(double)i/N)+0.3; if(n<=cur||exp((cur-n)/T)>(r()%100000)/1e5)cur=n; else S=o;
  if(n<best){best=n; printf("gap %d (iter %d)\n",n,i);for(auto&q:S){for(int z:q)putchar(z?'#':'.');puts("");}fflush(stdout);}}
 printf("final best %d\n",best);}
