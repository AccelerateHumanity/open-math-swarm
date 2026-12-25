// Reads graph6 (connected graphs, n<=24). For each graph with Roman domination number > K = ceil(2n/3)
// (Corollary 6 settles the others) looks for a winning placement of K cops: first random placements,
// then (if few enough) all placements. Reports graphs for which none is found.
// usage: search_large [random tries] [exhaustive 0/1]
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 U; typedef array<signed char,24> Cf;
int n,dist_[24][24]; unsigned adj[24];
struct H{size_t operator()(const U&k)const{unsigned long long a=k,b=k>>64;a^=b*0x9E3779B97F4A7C15ULL;a^=a>>31;a*=0xBF58476D1CE4E5B9ULL;return a^(a>>29);}};
unordered_map<U,bool,H> memo; long nodes,cap; bool aborted;
U key(const Cf&c,int v){U k=v;for(int i=0;i<n;i++)k=(k<<5)|(U)c[i];return k;} // n<=24: 5+120 bits
bool solvw(const Cf&c,int v){double s=0;for(int u=0;u<n;u++)s+=ldexp(c[u],-dist_[u][v]);return s>=1;}
bool win(const Cf&c,int v);
bool good(const Cf&c,int v){if(c[v])return true;
 for(int w=0;w<n;w++)if((adj[v]>>w&1||w==v)&&!c[w]&&!solvw(c,w))return false; // robber may stay at w for ever
 for(int w=0;w<n;w++)if((adj[v]>>w&1||w==v)&&!c[w]&&!win(c,w))return false;return true;}
bool rec(const Cf&o,Cf&cur,int u,int w,int left,int v,bool mv){
 if(aborted)return false;
 if(u==n)return mv&&good(cur,v);
 if(left<2||w==n){return rec(o,cur,u+1,0,u+1<n?o[u+1]:0,v,mv);}
 if(rec(o,cur,u,w+1,left,v,mv))return true;
 if(adj[u]>>w&1){cur[u]-=2;cur[w]++;bool r=rec(o,cur,u,w,left-2,v,true);cur[u]+=2;cur[w]--;return r;}
 return false;}
bool win(const Cf&c,int v){if(c[v])return true;for(int w=0;w<n;w++)if(adj[v]>>w&1&&c[w]>=2)return true;
 if(!solvw(c,v))return false;U k=key(c,v);auto it=memo.find(k);if(it!=memo.end())return it->second;
 if(++nodes>cap){aborted=true;return false;}
 Cf cur=c;bool r=rec(c,cur,0,0,c[0],v,false);if(!aborted)memo[k]=r;return r;}
bool wins(const Cf&c){for(int x=0;x<n;x++)if(!solvw(c,x))return false;
 nodes=0;aborted=false;if(memo.size()>3000000)memo.clear();
 for(int x=0;x<n;x++)if(!win(c,x))return false;return true;}
long undecided=0,tested=0;
bool place(Cf&c,int v,int left){if(v==n-1){c[v]=left;tested++;bool r=wins(c);if(aborted)undecided++;return r;}
 for(int k=0;k<=left;k++){c[v]=k;if(place(c,v+1,left-k))return true;}return false;}
int roman(){int g=99;function<void(int,unsigned,int)>f=[&](int v,unsigned N,int s){
  int unc=n-__builtin_popcount(N);if(2*s+unc<g)g=2*s+unc;if(v==n||2*s+2>=g)return;
  for(int u=v;u<n;u++)f(u+1,N|adj[u]|1u<<u,s+1);};f(0,0,0);return g;}
int main(int ac,char**av){long tries=ac>1?atol(av[1]):200000;int exh=ac>2?atoi(av[2]):1;mt19937 R(1);string s;long tot=0,hard=0,bad=0;
 while(cin>>s){n=s[0]-63;memset(adj,0,sizeof adj);int b=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((s[1+b/6]-63)>>(5-b%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}
  int K=(2*n+2)/3;tot++;int g=roman();if(g<=K)continue;hard++;memo.clear();
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)dist_[i][j]=i==j?0:(adj[i]>>j&1)?1:50;
  for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)dist_[i][j]=min(dist_[i][j],dist_[i][k]+dist_[k][j]);
  bool ok=false;cap=20000;
  for(long t=0;t<tries&&!ok;t++){Cf c{};int left=K;static int P[]={1,1,1,2,2,2,2,3,4,4,4,5,6,8,8};
   while(left){int p=min(left,P[R()%15]);c[R()%n]+=p;left-=p;}ok=wins(c);}
  if(!ok&&exh){cap=2000000;undecided=tested=0;Cf c{};ok=place(c,0,K);
   if(!ok)cout<<"EXHAUSTED "<<s<<" n="<<n<<" K="<<K<<" gammaR="<<g<<" placements="<<tested<<" undecided="<<undecided<<endl;}
  else if(!ok)cout<<"NOTFOUND "<<s<<" n="<<n<<" K="<<K<<" gammaR="<<g<<endl;
  if(!ok)bad++;}
 cout<<"graphs "<<tot<<" gammaR>ceil(2n/3): "<<hard<<" without winning placement found: "<<bad<<endl;}
