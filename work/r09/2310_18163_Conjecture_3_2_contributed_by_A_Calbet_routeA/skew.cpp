// Skew version: ordered families with S_i cap T_j not inside an edge of G only for i<j. Max induced acyclic subgraph by annealing (Galinier-Lemamou-Bouzidi moves).
// usage: skew n a b seconds seed
#include <bits/stdc++.h>
using namespace std;typedef long long ll;
ll C(int n,int k){if(k<0||n<0||k>n)return 0;ll r=1;for(int i=1;i<=k;i++)r=r*(n-k+i)/i;return r;}
ll N(int a,int b){ll s=0;for(int i=2;i<=min(a,b);i++)s+=(1LL<<(i-2))*C(a+b-2*i,a-i);return s;}
int main(int c,char**v){int n=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);double tl=atof(v[4]);mt19937 R(atoi(v[5]));vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});int m=E.size();
 auto t0=chrono::steady_clock::now();map<int,int>hist;int gb=0;int runs=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<tl){int k=1+R()%n;set<int>G;if(R()%3==0){vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int i=0;i+1<n;i+=2){int x=min(p[i],p[i+1]),y=max(p[i],p[i+1]);for(int e=0;e<m;e++)if(E[e]==make_pair(x,y))G.insert(e);}for(int j=R()%3;j--;)G.insert(R()%m);}else while((int)G.size()<k)G.insert(R()%m);
  vector<char>bad(1<<n);bad[0]=1;vector<int>S,T;int full=(1<<n)-1;for(int e:G){int x=1<<E[e].first,y=1<<E[e].second;bad[x]=bad[y]=bad[x|y]=1;int cc=x|y,r=full&~cc;for(int s=r;s;s=(s-1)&r)if(__builtin_popcount(s)==a-2){int q=r&~s;for(int t=q;t;t=(t-1)&q)if(__builtin_popcount(t)==b-2){S.push_back(s|cc);T.push_back(t|cc);}}}
  int V=S.size();vector<int>L;vector<char>in(V);int best=0;vector<int>bs;
  for(double Te=0.6;Te>0.08;Te*=0.995)for(int q=0;q<400;q++){int x=R()%V;if(in[x])continue;int s=S[x],t=T[x];
    // x at position p conflicts with y before p if bad[S_y&T_x], y after p if bad[S_x&T_y]
    int suf=0;for(int y:L)suf+=bad[s&T[y]];int cur=suf,bc=cur,bp=0,ct=1;for(int p=0;p<(int)L.size();p++){int y=L[p];cur-=bad[s&T[y]];cur+=bad[S[y]&t];if(cur<bc){bc=cur;bp=p+1;ct=1;}else if(cur==bc&&R()%++ct==0)bp=p+1;}
    if(bc>1&&exp(-(bc-1)/Te)<(R()%100000)/1e5)continue;
    vector<int>M;for(int p=0;p<=(int)L.size();p++){if(p==bp)M.push_back(x);if(p<(int)L.size()){int y=L[p];if(p<bp?bad[S[y]&t]:bad[s&T[y]]){in[y]=0;}else M.push_back(y);}}in[x]=1;L=M;
    if((int)L.size()>best){best=L.size();bs=L;}}
  hist[best]++;runs++;if(best>gb){gb=best;printf("best %d target %lld edges",best,N(a,b));for(int e:G)printf(" %d-%d",E[e].first,E[e].second);puts("");if(best>N(a,b)){puts("SKEW EXCESS");for(int x:bs)printf("%d %d\n",S[x],T[x]);break;}fflush(stdout);}}
 printf("done %d %d %d target %lld runs %d hist:",n,a,b,N(a,b),runs);for(auto&h:hist)printf(" %d:%d",h.first,h.second);puts("");}
