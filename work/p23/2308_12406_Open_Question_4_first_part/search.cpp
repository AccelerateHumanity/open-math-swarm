// For odd primes q: build BoseCh_2(q,1) in Z/(q^2-1) using F_q[x]/(x^2-n),
// check (a) some consecutive pair a,a+1 lies in B (first part, d=1),
// (b) whether {0,1,4,10,18,23,25} is contained in m*B+s for some m,s (second part).
// Non-unit m is impossible (0,1 in image forces gcd(m,M)=1), and for unit m = t^{-1}
// the shift is forced by the unique pair of B with difference t (relative difference set).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int main(int argc,char**argv){
  int Q=atoi(argv[1]);
  vector<int> R={0,1,4,10,18,23,25};
  vector<char> sieve(Q+1,1);
  for(int q=3;q<=Q;q++){
    bool pr=true; for(int d=2;d*d<=q;d++) if(q%d==0){pr=false;break;} if(!pr) continue;
    ll M=(ll)q*q-1;
    int n=2; while(true){ // non-residue
      ll r=1,b=n,e=(q-1)/2; while(e){if(e&1)r=r*b%q;b=b*b%q;e>>=1;} if(r==q-1)break; n++;}
    // find primitive element g = c + x for some c
    vector<ll> fac; {ll m=M; for(ll d=2;d*d<=m;d++) if(m%d==0){fac.push_back(d);while(m%d==0)m/=d;} if(m>1)fac.push_back(m);}
    auto mul=[&](pair<ll,ll>a,pair<ll,ll>b){return make_pair((a.first*b.first+a.second*b.second%q*n)%q,(a.first*b.second+a.second*b.first)%q);};
    auto pw=[&](pair<ll,ll>a,ll e){pair<ll,ll>r={1,0};while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;};
    pair<ll,ll> g; for(ll c=0;;c++){ g={c,1}; bool ok=true; for(ll p:fac){auto t=pw(g,M/p); if(t.first==1&&t.second==0){ok=false;break;}} if(ok)break; }
    vector<char> inB(M,0); vector<ll> B; pair<ll,ll> cur={1,0};
    for(ll a=0;a<M;a++){ if(cur.second==g.second){inB[a]=1;B.push_back(a);} cur=mul(cur,g);}
    if((ll)B.size()!=q){printf("q=%d size error\n",q);return 1;}
    bool consec=false; for(ll b:B) if(inB[(b+1)%M]) consec=true;
    if(!consec){printf("q=%d NO consecutive pair!\n",q);}
    if(q<7) continue;
    vector<ll> pairOf(M,-1); ll cnt=0;
    for(ll b1:B)for(ll b2:B) if(b1!=b2){ll d=(b2-b1+M)%M; if(pairOf[d]!=-1){printf("q=%d not RDS\n",q);return 1;} pairOf[d]=b1;cnt++;}
    int found=0;
    for(ll t=1;t<M;t++){ if(std::gcd(t,M)!=1) continue; ll b=pairOf[t]; if(b<0){printf("q=%d missing diff\n",q);return 1;}
      bool ok=true; for(int r:R){ if(!inB[(b+(ll)t*r)%M]){ok=false;break;} }
      if(ok){found++; if(found<=3) printf("q=%d FOUND t=%lld b=%lld\n",q,t,b);} }
    if(q%100<3) {fprintf(stderr,"done q=%d found=%d\n",q,found);}
  }
  printf("finished up to %d\n",Q);
}
