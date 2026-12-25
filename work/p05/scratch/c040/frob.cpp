#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
// g(a,b): largest n not = ax+by, x,y>=0, gcd(x,y)=1 ; scan n up to L
ll G(ll a,ll b,ll L){
  // for each n, need some y with 0<=y, b*y<=n, (n-b*y)%a==0, gcd((n-by)/a,y)==1
  ll inva=0; for(ll t=0;t<a;t++) if((b*t)%a==1){inva=t;break;}
  ll last=-1;
  for(ll n=L;n>=0;n--){
    ll y0=((n%a)*inva)%a; bool ok=false;
    for(ll y=y0;b*y<=n;y+=a){ ll x=(n-b*y)/a; if(std::gcd(x,y)==1){ok=true;break;} }
    if(!ok){return n;}
  }
  return -1;
}
int main(int argc,char**argv){
  int A=atoi(argv[1]); double c=atof(argv[2]);
  double worst1=1e9; ll w1a=0,w1b=0; double worst2=0; ll w2a=0,w2b=0;
  map<pair<ll,ll>,ll> memo;
  auto g=[&](ll a,ll b){ auto k=make_pair(a,b); auto it=memo.find(k); if(it!=memo.end())return it->second; ll r=G(a,b,(ll)(c*a*b)+100); if(r>(ll)(c*a*b)+100-a*b) fprintf(stderr,"bound? %lld %lld\n",a,b); memo[k]=r; return r;};
  for(ll a=2;a<=A;a++) for(ll b=2;b<=A;b++){ if(std::gcd(a,b)!=1) continue;
    ll gv=g(a,b); ll f=a*b-a-b; double r=(double)gv/f; if(r<worst1){worst1=r;w1a=a;w1b=b;}
    if(a>=3&&b>=3){ ll cc=b+1; while(std::gcd(cc,a)!=1) cc++; double r2=(double)g(a,cc)/gv; if(r2>worst2){worst2=r2;w2a=a;w2b=b;} }
  }
  printf("min g/f=%.4f at (%lld,%lld)  max ratio2=%.4f at (%lld,%lld)\n",worst1,w1a,w1b,worst2,w2a,w2b);
  // print small-ratio list
  vector<tuple<double,ll,ll,ll>> v; for(auto&[k,gv]:memo){ll a=k.first,b=k.second; if(a*b-a-b>0) v.push_back({(double)gv/(a*b-a-b),a,b,gv});}
  sort(v.begin(),v.end()); for(int i=0;i<15&&i<(int)v.size();i++) printf("%.4f a=%lld b=%lld g=%lld\n",get<0>(v[i]),get<1>(v[i]),get<2>(v[i]),get<3>(v[i]));
}
