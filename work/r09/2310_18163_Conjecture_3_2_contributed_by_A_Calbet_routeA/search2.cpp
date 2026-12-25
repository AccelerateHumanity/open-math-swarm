// Direct search for Calbet's Conjecture 3.2 with |A_i|=a,|B_i|=b inside [n], C_i=A_i cap B_i in edge set of a graph G on [n].
// Outer annealing on G, inner tabu search for the largest pairwise-compatible family.
// usage: search2 n a b inner_iters seed seconds [edges as letter pairs: fixed graph, restarts]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef uint16_t u16;
ll C(int n,int k){if(k<0||n<0||k>n)return 0;ll r=1;for(int i=1;i<=k;i++)r=r*(n-k+i)/i;return r;}
ll N(int a,int b){ll s=0;for(int i=2;i<=min(a,b);i++)s+=(1LL<<(i-2))*C(a+b-2*i,a-i);return s;}
int n,a,b;vector<pair<int,int>>E;mt19937 R;vector<uint8_t>bad;vector<u16>S,T;vector<int>bs;
int inner(const set<int>&G,ll iters){bad.assign(1<<n,0);bad[0]=1;S.clear();T.clear();
 for(int e:G){int x=1<<E[e].first,y=1<<E[e].second;bad[x]=bad[y]=bad[x|y]=1;}
 int full=(1<<n)-1;for(int e:G){int cc=1<<E[e].first|1<<E[e].second,r=full&~cc;for(int s=r;s;s=(s-1)&r)if(__builtin_popcount(s)==a-2){int q=r&~s;for(int t=q;t;t=(t-1)&q)if(__builtin_popcount(t)==b-2){S.push_back(s|cc);T.push_back(t|cc);}}}
 int V=S.size();vector<char>in(V);vector<int>cost(V);vector<int>tabu(V);vector<int>L;int best=0;ll last=0;
 auto tog=[&](int x,int d){u16 s=S[x],t=T[x];const uint8_t*B=bad.data();for(int y=0;y<V;y++)cost[y]+=d*(B[s&T[y]]|B[S[y]&t]);cost[x]-=d;
   if(d>0){in[x]=1;L.push_back(x);}else{in[x]=0;L.erase(find(L.begin(),L.end(),x));}};
 for(int it=1;it<=iters;it++){int bc=1<<30,bi=-1,ct=0;for(int x=0;x<V;x++){if(cost[x]>bc||in[x])continue;if(tabu[x]>it&&(int)L.size()+1-cost[x]<=best)continue;if(cost[x]<bc){bc=cost[x];bi=x;ct=1;}else if(R()%++ct==0)bi=x;}
  if(bi<0)continue;vector<int>rm;for(int y:L)if(bad[S[bi]&T[y]]|bad[S[y]&T[bi]])rm.push_back(y);for(int y:rm){tog(y,-1);tabu[y]=it+5+R()%10;}tog(bi,1);
  if((int)L.size()>best){best=L.size();last=it;bs=L;}
  if(it-last>iters/3){last=it;vector<int>M=L;for(int y:M)if(R()%4==0){tog(y,-1);tabu[y]=it+10;}}
 }return best;}
int main(int c,char**v){n=atoi(v[1]);a=atoi(v[2]);b=atoi(v[3]);ll it=atoll(v[4]);R.seed(atoi(v[5]));double tl=atof(v[6]);ll tg=N(a,b);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});int m=E.size();
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 map<int,int>hist;map<set<int>,int>memo;int gb=0;
 {set<int>G;for(int e=0;e<m;e++)if(E[e].first%2==0&&E[e].second==E[e].first+1)G.insert(e);int r=inner(G,it*5);printf("perfect matching: %d (target %lld)\n",r,tg);fflush(stdout);}
 while(el()<tl){set<int>G;if(c>7){for(int i=7;i<c;i++){int x=v[i][0]-'a',y=v[i][1]-'a';for(int e=0;e<m;e++)if(E[e]==make_pair(x,y))G.insert(e);}int r=inner(G,it);hist[r]++;if(r>gb){gb=r;printf("given graph best %d target %lld\n",r,tg);fflush(stdout);if(r>tg){puts("EXCESS");for(int x:bs)printf("%d %d\n",S[x],T[x]);return 0;}}continue;}int k=1+R()%(n);while((int)G.size()<k)G.insert(R()%m);int cur=inner(G,it);double Te=2;
  for(int step=0;step<60&&el()<tl;step++){set<int>H=G;int mv=R()%3;if(mv==0||H.size()<2)H.insert(R()%m);else{auto i=H.begin();advance(i,R()%H.size());H.erase(i);if(mv==1)H.insert(R()%m);}
   if(H.size()>12)continue;int r;if(memo.count(H))r=memo[H];else{r=inner(H,it);memo[H]=r;}hist[r]++;
   if(r>gb||r>tg){gb=max(gb,r);printf("best %d target %lld |G|=%zu:",r,tg,H.size());for(int e:H)printf(" %d-%d",E[e].first,E[e].second);puts("");if(r>tg){puts("EXCESS");for(int x:bs)printf("%d %d\n",S[x],T[x]);return 0;}fflush(stdout);}
   if(r>=cur||exp((r-cur)/Te)>(R()%10000)/1e4){cur=r;G=H;}Te*=0.95;}}
 printf("done n=%d a=%d b=%d target=%lld graphs=%zu; hist:",n,a,b,tg,memo.size());for(auto&h:hist)printf(" %d:%d",h.first,h.second);puts("");}
