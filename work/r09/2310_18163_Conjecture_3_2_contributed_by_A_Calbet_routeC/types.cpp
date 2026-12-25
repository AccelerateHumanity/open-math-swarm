// Weighted type search for Calbet Conj 3.2 with size-forced intersections.
// Edge type (S,T), S cap T in E(G): filled by all splits of a fresh ground F of size a+b-|S|-|T| (grounds nested), weight binom.
// Terminal type S cap T = empty: filled by the standard extremal family for (a-|S|,b-|T|) on fresh ground (nested). mode 1: no terminals.
// usage: types n a b iters seed seconds mode [edges ab cd ...]
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll C(int n,int k){if(k<0||n<0||k>n)return 0;ll r=1;for(int i=1;i<=k;i++)r=r*(n-k+i)/i;return r;}
ll N(int a,int b){ll s=0;for(int i=2;i<=min(a,b);i++)s+=(1LL<<(i-2))*C(a+b-2*i,a-i);return s;}
struct T{int s,t,k,l,g;bool e;ll w;};
int main(int c,char**v){int n=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);ll iters=atoll(v[4]);mt19937 R(atoi(v[5]));double tl=atof(v[6]);int mode=atoi(v[7]);
 ll tg=N(a,b),tr=tg-(mode?(1LL<<(n/2))*N(a-n/2,b-n/2):0);auto t0=chrono::steady_clock::now();ll gb=0;map<ll,int>hist;int cnt=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){
  set<int>E;if(c>8){for(int i=8;i<c;i++)E.insert(1<<(v[i][0]-'0')|1<<(v[i][1]-'0'));}else{int m=1+R()%(n+1);while((int)E.size()<m){int x=R()%n,y=R()%n;if(x!=y)E.insert(1<<x|1<<y);}}
  vector<char>bad(1<<n,0);bad[0]=1;for(int e:E){bad[e]=bad[e&-e]=bad[e&(e-1)]=1;}
  vector<T>P;int full=(1<<n)-1;
  auto add=[&](int s,int t){int k=__builtin_popcount(s),l=__builtin_popcount(t);bool e=s&t;if(!e&&(mode||!(s|t)))return;T x{s,t,k,l,a+b-k-l-(e?0:2),e,0};if(k>a||l>b)return;x.w=e?C(a+b-k-l,a-k):N(a-k,b-l);if(x.w>0)P.push_back(x);};
  for(int s=0;s<=full;s++){for(int e:E)if((s&e)==e){int q=full&~s;for(int t=q;;t=(t-1)&q){add(s,t|e);if(!t)break;}}int q=full&~s;for(int t=q;;t=(t-1)&q){add(s,t);if(!t)break;}}
  auto ok=[&](const T&i,const T&j){int X=i.s&j.t;if(!bad[X])return true;if(a-i.k+b-j.l>max(i.g,j.g))return X!=0||mode==1;return false;};
  int V=P.size();vector<vector<int>>non(V);for(int i=0;i<V;i++)for(int j=0;j<i;j++)if(!ok(P[i],P[j])||!ok(P[j],P[i])){non[i].push_back(j);non[j].push_back(i);}
  vector<char>in(V);vector<ll>cost(V),tabu(V);ll cur=0,best=0,last=0;vector<int>bs;
  auto tog=[&](int x){ll d=in[x]?-P[x].w:P[x].w;in[x]^=1;cur+=d;for(int y:non[x])cost[y]+=d;};
  for(ll it=1;it<=iters;it++){double bd=-1e300;int bi=-1,ct=0;for(int x=0;x<V;x++)if(!in[x]){ll d=P[x].w-cost[x];if(tabu[x]>it&&cur+d<=best)continue;if(d>bd){bd=d;bi=x;ct=1;}else if(d==bd&&R()%++ct==0)bi=x;}
   if(bi<0)continue;for(int y:non[bi])if(in[y]){tog(y);tabu[y]=it+5+R()%10;}tog(bi);
   if(cur>best){best=cur;last=it;bs.clear();for(int x=0;x<V;x++)if(in[x])bs.push_back(x);}
   if(it-last>iters/4){last=it;for(int x=0;x<V;x++)if(in[x]&&R()%3==0){tog(x);tabu[x]=it+10;}}}
  hist[best]++;cnt++;
  if(best>gb){gb=best;printf("best %lld target %lld trunc %lld edges:",best,tg,tr);for(int e:E)printf(" %d%d",__builtin_ctz(e),31-__builtin_clz(e));puts("");
   if(best>tg||getenv("SHOW")){if(best>tg)puts("EXCESS");for(int x:bs){for(int i=0;i<n;i++)putchar(".ABC"[(P[x].s>>i&1)+2*(P[x].t>>i&1)]);printf(" w%lld\n",P[x].w);}}fflush(stdout);if(best>tg)return 0;}}
 printf("done n=%d a=%d b=%d mode=%d target %lld trunc %lld graphs %d; top:",n,a,b,mode,tg,tr,cnt);int q=0;for(auto h=hist.rbegin();h!=hist.rend()&&q<5;++h,++q)printf(" %lld:%d",h->first,h->second);puts("");}
