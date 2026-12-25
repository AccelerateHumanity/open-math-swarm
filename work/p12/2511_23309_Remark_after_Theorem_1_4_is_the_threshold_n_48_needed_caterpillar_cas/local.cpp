// Repair of Lemma 7.8 (Case 3): local uniqueness check for each parameter set (n,r,b1,b2,H=d1-2,E=d3-2,i).
// usage: local nlo nhi [verbose]
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
static u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
long long C(int n,int k){ if(k<0||k>n)return 0; long long r=1; for(int i=1;i<=k;i++)r=r*(n-k+i)/i; return r;}
int n,r,S,H,E,b1,b2,m,verbose; vector<int> P; int val[200]; bool known[200];
unordered_map<u64,pair<int,vector<int>>> M; int I,target; long long bad; vector<int> bads;
u64 sig(){ u64 h=7; auto add=[&](u64 x){h=mix(h^x);};
  auto in=[&](int p){return p>=1&&p<=r;};
  for(int p:P) if(known[p]) add(1000*p+val[p]);
  for(int d:{b1,I}){ vector<int> v; for(int c:{b1,b2})for(int s:{-1,1}){int p=c+s*d; if(in(p))v.push_back(val[p]);} sort(v.begin(),v.end()); add(77); for(int x:v)add(x);}
  int D=E+3;
  // level pairs inside P
  for(int p:P){int q=r+1-p; if(q>=p&&find(P.begin(),P.end(),q)!=P.end()){add(555+p);add(min(val[p],val[q]));add(max(val[p],val[q]));}}
  for(int s=1;s<=E+1;s++)for(int t=1;t<=E;t++){ // high vertex at an end
    if(I<b1&&b1+D+s+t<=m){long long f=0;for(int c:{b1,b2})for(int g:{-1,1})if(in(c+g*b1))f+=C(val[c+g*I],t)*C(val[c+g*b1]+1,s);add(f);}
    if(I>b1&&I+D+s+t<=m){long long f=0;for(int c:{b1,b2})for(int g:{-1,1})if(in(c+g*I))f+=C(val[c+g*b1],t)*C(val[c+g*I]+1,s);add(f);} }
  for(int s=1;s<=E+1;s++)for(int t=1;t<=E+1;t++) if(I+b1+s+t+D-1<=m){long long f=0;for(int c:{b1,b2})for(int g:{-1,1})if(in(c+g*I)&&in(c-g*b1))f+=C(val[c+g*I]+1,s)*C(val[c-g*b1]+1,t);add(f);}
  return h;}
void go(size_t k,int left){ if(k==P.size()){ u64 h=sig(); auto it=M.find(h); if(it==M.end()){vector<int> v; if(verbose){for(int p:P)v.push_back(val[p]);} M[h]={val[target],v};} else if(it->second.first!=val[target]){bad++; if(verbose&&bad<=1){printf("n=%d r=%d S=%d H=%d E=%d b1=%d b2=%d i=%d target=%d pos",n,r,S,H,E,b1,b2,I,target);for(int p:P)printf(" %d",p);printf(" : ");for(int x:it->second.second)printf("%d ",x);printf("| ");for(int p:P)printf("%d ",val[p]);puts("");}} return;}
  for(int v=0;v<=min(E,left);v++){val[P[k]]=v;go(k+1,left-v);} }
int main(int c,char**v){ int lo=atoi(v[1]),hi=atoi(v[2]); verbose=c>3; long long tot=0; map<pair<int,int>,int> fails;
 for(n=lo;n<=hi;n++){ m=n/2+1; for(r=(n-4)/2;r<=n-8;r++){ S=n-r-2;
  for(b1=1;b1<=r;b1++){ if(4*b1<=r-8)continue; // case 2
   for(b2=b1+1;b2<=r;b2++){ if(b1>=r+1-b2)continue; if(6*(b2-b1)<=2*r-21)continue; // case 1
    for(E=1;E<=S;E++)for(H=E+1;2*H+E+1<=S;H++){ int q=(r-3+1)/2; // ceil((r-3)/2): need positions 1..q-1
     vector<pair<int,int>> jobs; for(int i=1;i<b1;i++)jobs.push_back({b1-i,i}); for(int i=1;b1+i<=q-1;i++)jobs.push_back({b1+i,i});
     for(auto jb:jobs){ target=jb.first;I=jb.second; if(target==b2)continue; memset(known,0,sizeof known); if(target>b1)for(int p=1;p<target;p++)known[p]=known[r+1-p]=1; 
       set<int> Q; for(int ce:{b1,b2})for(int d:{b1,I})for(int g:{-1,1}){int p=ce+g*d;if(p>=1&&p<=r)Q.insert(p);} Q.erase(b1);Q.erase(b2); P.assign(Q.begin(),Q.end()); memset(val,0,sizeof val); val[b1]=val[b2]=H; if(!Q.count(target)){puts("??");}
       M.clear();bad=0;tot++;go(0,S-2*H); if(bad)fails[{n,S}]++; } } } } }
  printf("n=%d parameter sets so far=%lld",n,tot); for(auto&f:fails)if(f.first.first==n)printf(" [S=%d: %d unresolved]",f.first.second,f.second); puts(""); fflush(stdout);} }
