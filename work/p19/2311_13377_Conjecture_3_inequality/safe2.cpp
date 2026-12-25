// State (R,K): R = not known absent, K = known present, U=R\K. X={u in U: K=>u}, Y={u in U: u=>K} (K empty: X=Y=R).
// cost(a,b) = min # of unexposed interior vertices on an a-b path in R.
// Invariant: cost<=D-1 for a in X+Term(K), b in Y+Init(K).
// Safe query z in X+Y : R-z keeps the invariant (present answer keeps it automatically? we check too).
// Stop: exists P in U,|P|<=D-1, K+P strong and each other u in U has in- and out-neighbour in K+P; or |R|<=3; or |U|<=D-1 with R strong.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;typedef unsigned U;
int Dmin=3,Dmax=99;int n,D;U o[16],in_[16];
#define FOR(z,S) for(U _##z=(S),z;_##z&&(z=__builtin_ctz(_##z),1);_##z&=_##z-1)
U reach(U R,U s,U*a){U S=s,f=s;while(f){U g=0;FOR(u,f)g|=a[u];f=g&~S&R;S|=f;}return S;}
bool strong(U R){if(!R)return 0;U s=R&-R;return reach(R,s,o)==R&&reach(R,s,in_)==R;}
void sets(U R,U K,U&X,U&Y,U&Tm,U&In){U V=R&~K;X=Y=V;FOR(k,K){X&=o[k];Y&=in_[k];}Tm=In=0;
  if(K){FOR(k,K){if(reach(K,1u<<k,in_)==K)Tm|=1u<<k;if(reach(K,1u<<k,o)==K)In|=1u<<k;}}}
bool inv(U R,U K){U X,Y,T,I;sets(R,K,X,Y,T,I);U A=X|T,B=Y|I;
  FOR(a,A){ // 0-1 bfs : cost to arrive at v = unexposed interior count
    U done=1u<<a; // set of vertices expanded-from
    U fr=done;int c=0;U arrived=done;
    // level c: vertices usable as current with c unexposed interior
    U cur=1u<<a;
    while(1){ // close under K for free
      U cl=cur;while(1){U g=0;FOR(u,cl)g|=o[u];g&=R;arrived|=g;U nk=g&K&~cl&~done;if(!nk)break;cl|=nk;}
      done|=cl;
      if((B&~arrived)==0)break;
      if(c==D-1)return 0;
      U g=0;FOR(u,cl)g|=o[u];U nx=g&R&~K&~done;if(!nx)return 0;c++;cur=nx;}
  }return 1;}
bool stopc(U R,U K){U V=R&~K;if(__builtin_popcount(R)<=3)return 1;if(__builtin_popcount(V)<=D-1)return strong(R);
  if(!K)return 0;
  for(U P=V;;P=(P-1)&V){if(__builtin_popcount(P)<=D-1){U Q=K|P;bool ok=1;FOR(u,V&~P)if(!(o[u]&Q)||!(in_[u]&Q)){ok=0;break;}if(ok&&strong(Q))return 1;}if(!P)break;}
  return 0;}
int main(int c,char**v){n=atoi(v[1]);if(c>4)Dmin=atoi(v[4]);if(c>5)Dmax=atoi(v[5]);ll N=c>2?atoll(v[2]):0;double bias=c>3?atof(v[3]):.5;mt19937_64 g(5);U F=(1u<<n)-1;vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});int M=P.size();
 ll stuck=0,states=0,prbad=0,Tst=0,tot=0,lost=0;int shown=0;
 for(ll x=0;x<(N?N:1LL<<M);x++){memset(o,0,sizeof o);for(int i=0;i<n;i++)o[i]|=1u<<((i+1)%n);double bb=bias;if(bias<0)bb=(g()%50+5)/100.;
  for(int b=0;b<M;b++){auto[i,j]=P[b];bool h=N?(g()%100000<bb*100000):(x>>b&1);if(h)o[i]|=1u<<j;else o[j]|=1u<<i;}
  for(int i=0;i<n;i++)in_[i]=F&~o[i]&~(1u<<i);
  for(D=3;!inv(F,0);D++); if(D<Dmin||D>Dmax)continue; {}
  tot++;
  unordered_map<ll,int> memo;bool any=0;
  // returns winning (exists strategy); also records greedy-stuck states
  function<int(U,U)> go=[&](U R,U K)->int{ll key=(ll)R<<20|K;auto it=memo.find(key);if(it!=memo.end())return it->second;states++;
    int r=0;if(stopc(R,K))r=1;else{U X,Y,T,I;sets(R,K,X,Y,T,I);int mv=0;FOR(z,X|Y){U b=1u<<z;if(!inv(R&~b,K))continue;if(!inv(R,K|b)){prbad++;continue;}mv++;int q=go(R&~b,K)&go(R,K|b);r|=q;}
     if(!mv){stuck++;any=1;if(shown<4){shown++;printf("stuck D=%d R=%x K=%x X=%x Y=%x o:",D,R,K,X,Y);for(int i=0;i<n;i++)printf(" %x",o[i]);puts("");}}}
    return memo[key]=r;};
  if(!go(F,0))lost++;Tst+=any;
 }
 printf("n=%d T=%lld states=%lld stuck states=%lld in %lld T; presence breaks inv: %lld; T with no winning strategy: %lld\n",n,tot,states,stuck,Tst,prbad,lost);
}
