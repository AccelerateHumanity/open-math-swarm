#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n; u64 poly; u64 mul(u64 a,u64 b){u64 r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a>>n&1)a^=poly;}return r;}
int main(int argc,char**argv){int n0=atoi(argv[1]),n1=atoi(argv[2]);
for(n=n0;n<=n1;n++){u64 N=(1ULL<<n)-1;
 // find primitive poly
 vector<u64> pf; {u64 m=N;for(u64 p=2;p*p<=m;p++) if(m%p==0){pf.push_back(p);while(m%p==0)m/=p;} if(m>1)pf.push_back(m);}
 for(u64 c=1;c<(1ULL<<n);c+=2){poly=(1ULL<<n)|c; auto pw=[&](u64 e){u64 r=1,b=2; if(n==1)b=1; while(e){if(e&1)r=mul(r,b);b=mul(b,b);e>>=1;}return r;};
  if(pw(N)!=1) continue; bool ok=true; for(u64 p:pf) if(pw(N/p)==1){ok=false;break;} if(ok)break;}
 vector<unsigned> al(N); u64 x=1; for(u64 l=0;l<N;l++){al[l]=x; x=mul(x,n==1?1:2);}
 u64 mask=0; for(int j=0;j<n;j++){u64 e=1ULL<<j,s=0,y=e; for(int t=0;t<n;t++){s^=y;y=mul(y,y);} if(s&1) mask|=1ULL<<j;}
 vector<char> T(N); for(u64 l=0;l<N;l++) T[l]=__builtin_parityll(al[l]&mask);
 vector<long long> G(n+1);
 for(int i=1;i<=n;i++){u64 e=((1ULL<<i)+1)%N; long long s=0; u64 a=0; for(u64 l=0;l<N;l++){ s+= (T[a]^T[(N-l)%N])?-1:1; a+=e; if(a>=N)a-=N;} G[i]=s;}
 printf("n=%d:",n); bool bad=false; for(int i=1;i<n;i++){int g=__gcd(i,n); printf(" %lld",G[i]); if(G[i]!=G[g]) bad=true;} printf(bad?"  MISMATCH\n":"\n"); fflush(stdout);}
}
