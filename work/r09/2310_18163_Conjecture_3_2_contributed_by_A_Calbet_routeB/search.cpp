// Local search for large systems (A_i,B_i) of Calbet's Conjecture 3.2 with a prescribed graph G of
// allowed pairs A_i\cap B_i.  usage: search a b N iters seed mode [edges x y x y ...]
// mode 0: given edges.  mode m>0: random graphs with up to m edges, repeated until killed (iters each).
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int a,b,N; mt19937_64 rng;
struct Res{int best; vector<pair<U,U>> sol;};
Res run(vector<U> E,long iters){
  vector<pair<U,U>> P; 
  for(U c:E) for(U A=0;A<(1u<<N);A++) if(__builtin_popcount(A)==a&&(A&c)==c) for(U B=0;B<(1u<<N);B++) if((B&A)==c&&__builtin_popcount(B)==b) P.push_back({A,B});
  int n=P.size(); vector<char> bad(1u<<N,0); for(U c:E){bad[c]=1;bad[c&-c]=1;bad[c&(c-1)]=1;} bad[0]=1;
  vector<vector<int>> adj(n);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++) if(bad[P[i].first&P[j].second]||bad[P[j].first&P[i].second]){adj[i].push_back(j);adj[j].push_back(i);}
  vector<int> cnt(n,0),pos(n,0); vector<char> in(n,0); vector<long> tabu(n,0);
  vector<vector<int>> bk(4); auto cl=[&](int c){return c>3?3:c;};
  auto rem=[&](int v){auto&L=bk[cl(cnt[v])];int p=pos[v];L[p]=L.back();pos[L[p]]=p;L.pop_back();};
  auto ins=[&](int v){auto&L=bk[cl(cnt[v])];pos[v]=L.size();L.push_back(v);};
  for(int i=0;i<n;i++)ins(i);
  int sz=0; Res r{0,{}};
  auto add=[&](int v){rem(v);in[v]=1;sz++;for(int w:adj[v]){if(!in[w]&&cl(cnt[w])!=cl(cnt[w]+1)){rem(w);cnt[w]++;ins(w);}else cnt[w]++;}};
  auto del=[&](int v,long t){in[v]=0;sz--;tabu[v]=t;ins(v);for(int w:adj[v]){if(!in[w]&&cl(cnt[w])!=cl(cnt[w]-1)){rem(w);cnt[w]--;ins(w);}else cnt[w]--;}};
  for(long t=1;t<=iters;t++){
    int v=-1; if(!bk[0].empty()) v=bk[0][rng()%bk[0].size()];
    else { for(int k=1;k<=3&&v<0;k++){ if(k==1&&rng()%2000==0)continue; auto&L=bk[k]; if(L.empty())continue; long bt=LONG_MAX; for(int q=0;q<12;q++){int w=L[rng()%L.size()]; if(tabu[w]<=t&&tabu[w]<bt){bt=tabu[w];v=w;}}}}
    if(v<0)continue;
    if(cnt[v]) {vector<int> d; for(int w:adj[v]) if(in[w]) d.push_back(w); for(int w:d) del(w,t+5+rng()%10);}
    add(v);
    if(sz>r.best){r.best=sz;r.sol.clear();for(int i=0;i<n;i++)if(in[i])r.sol.push_back(P[i]);}
  } return r;}
int main(int c,char**v){a=atoi(v[1]);b=atoi(v[2]);N=atoi(v[3]);long it=atol(v[4]);rng.seed(atoi(v[5]));int m=atoi(v[6]);
  if(!m){vector<U>E;for(int i=7;i+1<c;i+=2)E.push_back(1u<<atoi(v[i])|1u<<atoi(v[i+1]));auto r=run(E,it);printf("best %d\n",r.best);
    U u=0;for(auto&p:r.sol)u|=p.first|p.second;printf("support %d\n",__builtin_popcount(u)); if(getenv("SHOW"))for(auto&p:r.sol){for(int i=0;i<N;i++)putchar(".ABC"[(p.first>>i&1)+2*(p.second>>i&1)]);puts("");} return 0;}
  int B=0; map<int,int>h; for(int k=0;;k++){ set<U>S;int e=1+rng()%m;while((int)S.size()<e){int x=rng()%N,y=rng()%N;if(x!=y)S.insert(1u<<x|1u<<y);}
    auto r=run(vector<U>(S.begin(),S.end()),it);h[r.best]++; if(r.best>=B){B=r.best;printf("k=%d best %d edges:",k,B);for(U s:S)printf(" %d%d",__builtin_ctz(s),31-__builtin_clz(s));puts("");fflush(stdout);} }
}
