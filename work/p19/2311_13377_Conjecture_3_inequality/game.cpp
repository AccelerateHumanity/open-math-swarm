// "Query game" for the first phase: state (R, y, Y). Invariant: d_R(x,z)<=d for all x in R, z in Y+{y}.
// Pick w in Y; both answers (absent: R-w,Y-w ; present: y:=w, Y:=Y cap N^-(w)) must keep the invariant to the end.
// d := max(diam,3). Counts T for which the game is lost, and how local rules for w perform.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned U;
int n,D;U o[20],in_[20];
int distTo(U R,int y,int*dist){U S=1u<<y,f=S;int k=0;dist[y]=0;while(1){U g=0,t=f;while(t){int u=__builtin_ctz(t);t&=t-1;g|=in_[u];}f=g&~S&R;if(!f)break;k++;S|=f;t=f;while(t){int u=__builtin_ctz(t);t&=t-1;dist[u]=k;}}return S==R?k:99;}
bool inv(U R,U Yp){int z[20];while(Yp){int y=__builtin_ctz(Yp);Yp&=Yp-1;if(distTo(R,y,z)>D)return 0;}return 1;}
unordered_map<ll,char> memo;
bool win(U R,U Y,int y){ // invariant holds
  if(!Y||__builtin_popcount(R)<=3)return 1;
  ll key=((ll)R<<25)|((ll)Y<<5)|(y+1);auto it=memo.find(key);if(it!=memo.end())return it->second;
  bool r=0;U t=Y;while(t&&!r){int w=__builtin_ctz(t);t&=t-1;U R2=R&~(1u<<w),Y2=Y&~(1u<<w);U yp=Y2|(y>=0?1u<<y:0);
    if(inv(R2,yp)&&win(R2,Y2,y)&&win(R,Y&in_[w],w))r=1;}
  memo[key]=r;return r;}
// rule-based: score lower better; ties: "any" (all ties must work) 
int rule;
double sc(U R,U Y,int y,int w){int z[20];
  switch(rule){case 0:return __builtin_popcount(in_[w]&R);
  case 1:return -distTo(R,w,z);
  case 2:{int e=distTo(R,w,z);int c=0;for(U t=R;t;t&=t-1)c+=z[__builtin_ctz(t)]==e;return -(e*100+c);}
  case 3:{distTo(R,w,z);int c=0;for(U t=R;t;t&=t-1)c+=z[__builtin_ctz(t)];return -c;}
  case 4:return __builtin_popcount(in_[w]&Y);
  case 5:return -distTo(R,w,z)*100+__builtin_popcount(in_[w]&R);}
  return 0;}
int firstfail; 
bool runr(U R,U Y,int y){if(!Y||__builtin_popcount(R)<=3)return 1;
  ll key=((ll)R<<25)|((ll)Y<<5)|(y+1);auto it=memo.find(key);if(it!=memo.end())return it->second;
  int bw=-1;double b=1e18;for(U t=Y;t;t&=t-1){int w=__builtin_ctz(t);double s=sc(R,Y,y,w);if(s<b)b=s,bw=w;}
  int w=bw;U R2=R&~(1u<<w),Y2=Y&~(1u<<w);U yp=Y2|(y>=0?1u<<y:0);
  bool r=inv(R2,yp)&&runr(R2,Y2,y)&&runr(R,Y&in_[w],w);memo[key]=r;return r;}
int main(int c,char**v){n=atoi(v[1]);ll N=c>2?atoll(v[2]):0;double bias=c>3?atof(v[3]):.5;mt19937_64 g(c>4?atoi(v[4]):1);vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});
 int M=P.size();U F=(1u<<n)-1;ll tot[20]={0},lost[20]={0},rl[6][20]={{0}};ll lim=N?N:1LL<<M;bool shown=0;
 for(ll x=0;x<lim;x++){memset(o,0,sizeof o);for(int i=0;i<n;i++)o[i]|=1u<<((i+1)%n);
  for(int b=0;b<M;b++){auto[i,j]=P[b];bool f=N?(g()%100000<bias*100000):(x>>b&1);if(f)o[i]|=1u<<j;else o[j]|=1u<<i;}
  for(int i=0;i<n;i++)in_[i]=F&~o[i]&~(1u<<i);
  int z[20],d=0;for(int i=0;i<n;i++)d=max(d,distTo(F,i,z));D=max(d,3);
  tot[d]++;memo.clear();if(!win(F,F,-1)){lost[d]++;if(!shown){shown=1;printf("lost example d=%d:",d);for(int i=0;i<n;i++)printf(" %x",o[i]);puts("");}}
  for(rule=0;rule<6;rule++){memo.clear();if(!runr(F,F,-1))rl[rule][d]++;}
 }
 for(int d=2;d<n;d++)if(tot[d]){printf("n=%d d=%d tot=%lld lost=%lld rules:",n,d,tot[d],lost[d]);for(int r=0;r<6;r++)printf(" %lld",rl[r][d]);puts("");}
}
