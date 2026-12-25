// Weighted-clique local search for Calbet's Conjecture 3.2.
// Universe U=[n], graph G on U (edges = the allowed A_k cap B_k).
// Type (S,T): S cap T is an edge of G, or empty (then completed recursively with fresh edges outside U).
// Two types compatible iff S cap T' and S' cap T are not contained in any edge of G.
// Weight = number of (a,b) pairs a type contributes after completing outside U.
// usage: search n a b iters seed mode   (a=0 : asymptotic weights p=1/2; target 2^(n-1))
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
ll C(int n,int k){if(k<0||n<0||k>n)return 0;ll r=1;for(int i=1;i<=k;i++)r=r*(n-k+i)/i;return r;}
ll N(int a,int b){ll s=0;for(int i=2;i<=min(a,b);i++)s+=(1LL<<(i-2))*C(a+b-2*i,a-i);return s;}
int main(int c,char**v){int n=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);ll iters=atoll(v[4]);mt19937 R(atoi(v[5]));double tl=atof(v[6]);
 int mode=c>7?atoi(v[7]):0; // mode 1: drop the trivial type; 2: drop all types with S cap T empty
 ll target=a?N(a,b):(1LL<<(n-1));
 vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});
 // canonical graphs
 set<vector<int>> seen;vector<int> Gs;int m=E.size();
 if(n<=6){vector<vector<int>>perm;vector<int>p(n);iota(p.begin(),p.end(),0);do{vector<int>q(m);for(int e=0;e<m;e++){int x=p[E[e].first],y=p[E[e].second];if(x>y)swap(x,y);for(int f=0;f<m;f++)if(E[f]==make_pair(x,y))q[e]=f;}perm.push_back(q);}while(next_permutation(p.begin(),p.end()));
  vector<char>done(1<<m);for(int g=1;g<(1<<m);g++)if(!done[g]){Gs.push_back(g);for(auto&q:perm){int h=0;for(int e=0;e<m;e++)if(g>>e&1)h|=1<<q[e];done[h]=1;}}}
 ll global=0;auto t0=chrono::steady_clock::now();map<ll,int>hist;
 for(size_t gi=0;;gi++){ if(n<=6&&gi>=Gs.size())break; if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl)break;
  int g=0; if(n<=6)g=Gs[gi];else{double d=(R()%1000)/1000.0; if(R()%2){ // circulant
     int cs=1+R()%((1<<(n/2))-1);for(int e=0;e<m;e++){int d=E[e].second-E[e].first;d=min(d,n-d);if(cs>>(d-1)&1)g|=1<<e;} for(int k=R()%3;k--;)g^=1<<(R()%m);}
     else for(int e=0;e<m;e++)if((R()%1000)/1000.0<d)g|=1<<e; if(!g)continue;}
  vector<char>bad(1<<n);bad[0]=1;for(int e=0;e<m;e++)if(g>>e&1){int x=1<<E[e].first,y=1<<E[e].second;bad[x]=bad[y]=bad[x|y]=1;}
  vector<int>S,T;vector<ll>w;int full=(1<<n)-1;
  auto add=[&](int s,int t){int cc=s&t;ll W; if(!cc&&(mode==2||(mode==1&&!(s|t))))return; int k=__builtin_popcount(s),l=__builtin_popcount(t);
    if(a){W=cc?C(a+b-k-l,a-k):N(a-k,b-l); if(k>a||l>b)W=0;}else W=cc?(1LL<<(n-__builtin_popcount(s|t))):(n-1-k-l>=0?(1LL<<(n-1-k-l)):0);
    if(W>0){S.push_back(s);T.push_back(t);w.push_back(W);}};
  for(int e=-1;e<m;e++){int cc=0;if(e>=0){if(!(g>>e&1))continue;cc=1<<E[e].first|1<<E[e].second;}int r=full&~cc;
    for(int s=r;;s=(s-1)&r){int q=r&~s;for(int t=q;;t=(t-1)&q){add(s|cc,t|cc);if(!t)break;}if(!s)break;}}
  int V=S.size();
  vector<vector<int>>non(V);for(int i=0;i<V;i++)for(int j=0;j<i;j++)if(bad[S[i]&T[j]]||bad[S[j]&T[i]]){non[i].push_back(j);non[j].push_back(i);}
  // tabu: insert vertex, remove conflicts
  vector<char>in(V);vector<ll>cost(V);vector<ll>tabu(V);ll cur=0,best=0;vector<int>bs;
  auto tog=[&](int x){if(in[x]){in[x]=0;cur-=w[x];for(int y:non[x])cost[y]-=w[x];}else{in[x]=1;cur+=w[x];for(int y:non[x])cost[y]+=w[x];}};
  ll last=0;
  for(ll it=1;it<=iters;it++){ll bd=LLONG_MIN;int bi=-1,ct=0;for(int x=0;x<V;x++)if(!in[x]){ll d=w[x]-cost[x];if(tabu[x]>it&&cur+d<=best)continue;if(d>bd){bd=d;bi=x;ct=1;}else if(d==bd&&R()%++ct==0)bi=x;}
   if(bi<0)continue; for(int y:non[bi])if(in[y]){tog(y);tabu[y]=it+7+R()%10;} tog(bi);
   if(cur>best){best=cur;last=it;bs.clear();for(int x=0;x<V;x++)if(in[x])bs.push_back(x);}
   if(it-last>iters/4){last=it;for(int x=0;x<V;x++)if(in[x]&&R()%3==0){tog(x);tabu[x]=it+10;}}
   if(best>target)break;}
  hist[best]++; 
  if(best>global||best>target){global=max(global,best);printf("n=%d G=%x V=%d best=%lld target=%lld\n",n,g,V,best,target);if(best>target){printf("EXCESS! edges:");for(int e=0;e<m;e++)if(g>>e&1)printf(" %d%d",E[e].first,E[e].second);puts("");for(int x:bs){for(int i=0;i<n;i++)putchar("-ABC"[(S[x]>>i&1)|(T[x]>>i&1)<<1]);printf(" w%lld\n",w[x]);}}fflush(stdout);}
 }
 printf("done n=%d a=%d b=%d target %lld; hist:",n,a,b,target);for(auto&h:hist)printf(" %lld:%d",h.first,h.second);puts("");}
