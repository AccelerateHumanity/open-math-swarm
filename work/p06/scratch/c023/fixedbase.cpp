// Search for odd composite n (base-2 Fermat psp) with (1+X)^n == 1+X^n mod (n, X^r-2),
// r = least positive integer not dividing n(n-1).  Conjecture 7.1 of arXiv:2611.02280.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
static inline u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 powm(u64 b,u64 e,u64 m){u64 r=1%m;b%=m;while(e){if(e&1)r=mulm(r,b,m);b=mulm(b,b,m);e>>=1;}return r;}
bool isprime(u64 n){if(n<2)return false;for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(u64 a:{2,325,9375,28178,450775,9780504,1795265022}){u64 x=powm(a%n,d,n);if(x==0||x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s;i++){x=mulm(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
bool polytest(u64 n){
  u64 r=1; while(true){ if(((u128)n*(n-1))%r!=0) break; r++; }
  // exponentiate (1+X) mod X^r-2
  vector<u64> res(r,0),b(r,0),t(2*r,0); res[0]=1; b[0]=1; if(r>1) b[1]=1; else b[0]=(1+2)%n; // r>=3 always
  auto mul=[&](vector<u64>&A,vector<u64>&B){ vector<u128> c(2*r,0); vector<u64> out(r);
    for(u64 i=0;i<r;i++) if(A[i]) for(u64 j=0;j<r;j++){ c[i+j]+= (u128)A[i]*B[j]; if(c[i+j]>((u128)1<<125)) c[i+j]%=n; }
    for(u64 k=0;k<r;k++){ u64 lo=c[k]%n, hi=c[k+r]%n; out[k]=(lo+mulm(2,hi,n))%n;} A=out;};
  u64 e=n; while(e){ if(e&1) mul(res,b); e>>=1; if(e){ vector<u64> bb=b; mul(b,bb);} }
  vector<u64> want(r,0); want[0]=1; u64 q=n/r, m=n%r; want[m]=(want[m]+powm(2,q,n))%n;
  return res==want;
}
int main(int argc,char**argv){ u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); if(!(lo&1))lo++;
  u64 cnt=0,pass=0;
  for(u64 n=max<u64>(lo,5);n<hi;n+=2){ if(powm(2,n-1,n)!=1) continue; if(isprime(n)) continue; cnt++;
    if(polytest(n)){pass++; printf("COUNTEREXAMPLE %llu\n",n); fflush(stdout);} }
  printf("range [%llu,%llu): psp=%llu counterexamples=%llu\n",lo,hi,cnt,pass);
}
