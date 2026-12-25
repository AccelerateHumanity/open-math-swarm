#include "core.h"
// non-1-tough random graphs, reduce, look for local minima outside class C
u32 T0;
G cT(const G&g,u32 T,int u,int v,u32&T2,bool asT){if(u>v)swap(u,v);u32 x=T;bool any=(T>>u&1)||(T>>v&1);bool b=(T>>u&1)&&(T>>v&1);if(b)any=true;else if(any)any=asT;x&=~(1u<<v);if(any)x|=1u<<u;else x&=~(1u<<u);u32 lo=(1u<<v)-1;T2=(x&lo)|((x>>1)&~lo);return contract(g,u,v);}
bool cert(const G&g,u32 T){return ncomp(g,full(g.n)&~T)>__builtin_popcount(T);}
bool P(const G&g,u32 T){return cert(g,T)&&conn4(g);}
bool red(G&g,u32&T,int d,G g0,u32 t0){ // try contraction depth d
 vector<array<int,2>>E;for(int i=0;i<g0.n;i++)for(int j=i+1;j<g0.n;j++)if(g0.e(i,j))E.push_back({i,j});shuffle(E.begin(),E.end(),rng);
 for(auto&e:E)for(int o=0;o<2;o++){u32 t2;if(o&&((t0>>e[0]&1)==(t0>>e[1]&1)))continue;G h=cT(g0,t0,e[0],e[1],t2,o);if(d==1){if(P(h,t2)){g=h;T=t2;return true;}}else if(red(g,T,d-1,h,t2))return true;}
 return false;}
void delall(G&g,u32 T){vector<pair<int,int>>E;for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(g.e(i,j))E.push_back({i,j});shuffle(E.begin(),E.end(),rng);for(auto&e:E){if(__builtin_popcount(g.a[e.first])<=4||__builtin_popcount(g.a[e.second])<=4)continue;g.del(e.first,e.second);if(!conn4(g))g.add(e.first,e.second);}}
int main(int c,char**v){rng.seed(atoi(v[1]));double tl=atof(v[2]);int kmin=atoi(v[3]),kmax=atoi(v[4]);auto t0=chrono::steady_clock::now();map<u64,pair<int,string>>seen;long tot=0,start=0;map<int,int>sizes;int cand=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){
  int k=kmin+rng()%(kmax-kmin+1);G g;memset(&g,0,sizeof g);int s=k+1+(rng()%4==0);int extra=rng()%3==0?1+rng()%2:0;g.n=k+s+extra;if(g.n>24)continue;
  vector<double>w(k);for(auto&x:w)x=pow((rng()%1000+50)/1000.0,(rng()%3));
  auto pick=[&]{double S=0;for(double x:w)S+=x;double r=S*(rng()%100000)/1e5;for(int i=0;i<k;i++){r-=w[i];if(r<0)return i;}return k-1;};
  for(int i=0;i<s+extra;i++){int d=(i<s?4:3)+(rng()%5==0);if(i>=s){g.add(k+i,k+rng()%s);}int gu=0;while(__builtin_popcount(g.a[k+i]&full(k))<d&&gu++<200)g.add(k+i,pick());}
  int tt=rng()%(2*k);for(int i=0;i<tt;i++){int a=rng()%k,b=rng()%k;if(a!=b)g.add(a,b);}
  for(int it=0;it<40;it++){int a=min_element(g.a,g.a+k,[](u32 x,u32 y){return __builtin_popcount(x)<__builtin_popcount(y);})-g.a;if(__builtin_popcount(g.a[a])>=4)break;int b=rng()%k;if(a!=b)g.add(a,b);}
  u32 T=full(k);tot++;if(!P(g,T))continue;start++;
  delall(g,T);while(1){bool ok=false;for(int d=1;d<=3&&!ok;d++){G q=g;ok=red(q,T,d,g,T);if(ok){g=q;}}if(!ok)break;delall(g,T);}
  u64 K=key(g);auto it=seen.find(K);if(it!=seen.end()){it->second.first++;continue;}
  bool C=hasC(g);string S=str(g);seen[K]={1,S};
  if(C){printf("C %d %s\n",g.n,S.c_str());}
  else{int r=Cminor(g,20000);printf("%s n=%d m=%d %s\n",r==1?"nonC-reducible":(r==0?"*** NOCMINOR":"??? none-truncated"),g.n,g.m(),S.c_str());}
  fflush(stdout);}
 printf("tot %ld start %ld distinct %zu\n",tot,start,seen.size());for(auto&p:seen)printf("%d x %s\n",p.second.first,p.second.second.substr(0,60).c_str());}
