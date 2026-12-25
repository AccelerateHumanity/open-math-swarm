// E_n mod M via boustrophedon (Seidel-Entringer), N terms
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
vector<u64> eul(int N,u64 M){ vector<u64> E(N+1); vector<u64> row(1,1%M),nr; E[0]=1%M;
 for(int n=1;n<=N;n++){ nr.assign(n+1,0); // row n: nr[0]=0, nr[k]=nr[k-1]+row[n-k]
  for(int k=1;k<=n;k++){ nr[k]=(nr[k-1]+row[n-k])%M; } E[n]=nr[n]; row.swap(nr);} return E;}
int main(int argc,char**argv){ string mode=argv[1];
 if(mode=="s"){ // direct preperiod s(p^r)
  for(int p: {3,5,7,11,13}) for(int r=1;r<=5;r++){ u64 M=1; for(int i=0;i<r;i++)M*=p; u64 d=M/p*(u64)(lcm(p-1,4)); if(d>20000) continue;
   int N=d+3*r+20; auto E=eul(N,M); int s=0; for(int n=N-d;n>=0;n--){ if(E[n]!=E[n+d]){s=n+1;break;} }
   // criterion
   auto F=eul(r+2,(u64)1e18); // exact small? only valid small r
   printf("p=%d r=%d s=%d\n",p,r,s);} }
 else { int P=atoi(argv[2]); for(int p=3;p<=P;p++){ bool pr=true; for(int q=2;q*q<=p;q++) if(p%q==0)pr=false; if(!pr)continue;
   u64 M=(u64)p*p*p; u64 d=(u64)p*p*lcm(p-1,4); int N=d+10; auto E=eul(N,M); int hits=0;
   for(int n=0;n+2<=N;n++){ if(E[n+2]%p==0 && E[n+1]%(p*p)==0 && E[n]%M==0){ if(hits<5) printf("HIT p=%d n=%d\n",p,n); hits++;} }
   int c1=0,c2=0; for(int n=0;n+2<=N;n++){ if(E[n+2]%p==0 && E[n+1]%(p*p)==0) c2++; if(E[n+1]%p==0) c1++;}
   printf("p=%d N=%d hits=%d  (p|E: %d, two-level: %d)\n",p,N,hits,c1,c2); fflush(stdout);} }
}
