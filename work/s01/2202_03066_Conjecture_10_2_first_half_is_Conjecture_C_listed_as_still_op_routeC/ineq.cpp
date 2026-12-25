// tests g_m(mu) >= sum_{kappa} g_n(kappa), mu/kappa horizontal m-strip, n=m-1 (symmetric, alternating separately), prints missing sets
#include "routeA_sq.hpp"
typedef long long ll; vector<ll> S[12],A[12];
void strips(const P&mu,int m,function<void(P)>g){int L=mu.size();P k=mu;function<void(int,int)>go=[&](int i,int r){if(i==L){if(!r){P q;for(int x:k)if(x)q.push_back(x);g(q);}return;}int lo=i+1<L?mu[i+1]:0;for(int v=mu[i];v>=lo&&mu[i]-v<=r;v--){k[i]=v;go(i+1,r-(mu[i]-v));}k[i]=mu[i];};go(0,m);}
int main(int c,char**v){int K=atoi(v[1]);init(K*(K+1)/2);u64 h=inv(2);auto sg=[](u64 x){return x>M/2?-(ll)(M-x):(ll)x;};
 for(int m=1;m<=K;m++){int n=m*(m+1)/2;F T,D;squares(stair(m),true,T,D);auto t=toSchur(T,n),d=toSchur(D,n);S[m].resize(t.size());A[m]=S[m];string a,b;
  for(size_t i=0;i<t.size();i++){S[m][i]=sg(mul(h,add(t[i],d[i])));A[m][i]=sg(mul(h,add(t[i],d[i]?M-d[i]:0)));if(!S[m][i])a+=" "+str(parts[n][i]);if(!A[m][i])b+=" "+str(parts[n][i]);}
  printf("m=%d missing S:%s | A:%s\n",m,a.c_str(),b.c_str());if(m==1)continue;int o=n-m,f=0;string ks,ka;
  for(size_t i=0;i<t.size();i++){ll s=0,x=0;strips(parts[n][i],m,[&](P q){int j=idx[o][q];s+=S[m-1][j];x+=A[m-1][j];});
   if(S[m][i]<s||A[m][i]<x){if(f++<12)printf("  FAIL %s S %lld vs %lld A %lld vs %lld\n",str(parts[n][i]).c_str(),S[m][i],s,A[m][i],x);}
   if(S[m][i]<=s)ks+=" "+str(parts[n][i]);if(A[m][i]<=x)ka+=" "+str(parts[n][i]);}
  printf("  fails=%d\n  no room S:%s\n  no room A:%s\n",f,ks.substr(0,900).c_str(),ka.substr(0,900).c_str());fflush(stdout);}}
