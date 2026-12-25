// strict greedy 2-sumfree sequences S_{f,f+d}: compute preperiod k and period p of difference sequence
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
// returns terms up to value X
static vector<long long> gen(long long f,long long g,long long X,int t3=0){
  long long W=(X>>6)+2; vector<u64> S(W,0),Sum(W,0);
  vector<long long> terms;
  auto addterm=[&](long long t){
    // Sum |= S<<t
    long long ws=t>>6; int bs=t&63;
    for(long long i=W-1;i>=ws;i--){
      long long j=i-ws; u64 v=S[j]<<bs; if(bs && j>0) v|=S[j-1]>>(64-bs);
      Sum[i]|=v;
    }
    S[t>>6]|=1ULL<<(t&63); terms.push_back(t);
  };
  addterm(f); addterm(g);
  long long x=g+1;
  while(x<X){
    if(!((Sum[x>>6]>>(x&63))&1)) addterm(x);
    x++;
  }
  return terms;
}
int main(int argc,char**argv){
  long long f0=atoll(argv[1]),f1=atoll(argv[2]),d0=atoll(argv[3]),d1=atoll(argv[4]);
  long long Xmax=argc>5?atoll(argv[5]):(1LL<<26);
  for(long long f=f0;f<=f1;f++) for(long long d=d0;d<=d1;d++){
    long long X=1<<14; bool ok=false; long long K=-1,P=-1,T=0;
    while(X<=Xmax){
      auto tm=gen(f,f+d,X); T=tm.size();
      vector<long long> D(T-1); for(long long i=1;i<T;i++) D[i-1]=tm[i]-tm[i-1];
      long long n=D.size(), h=n/2;
      for(long long p=1;p<= (n-h)/6;p++){
        bool good=true; for(long long i=h;i+p<n;i++) if(D[i]!=D[i+p]){good=false;break;}
        if(good){ long long k=h; while(k>0 && D[k-1]==D[k-1+p]) k--; K=k;P=p; ok=true; break;}
      }
      if(ok) break; X*=2;
    }
    if(ok) printf("%lld %lld %lld %lld %lld\n",f,d,K,P,T); else printf("%lld %lld FAIL %lld\n",f,d,T);
    fflush(stdout);
  }
}
