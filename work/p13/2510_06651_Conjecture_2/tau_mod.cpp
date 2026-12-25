// Rigorous orbit separation by spanning tree counts tau(G(p,q)) = T(1,1).
// p*tau = prod_{j=1}^{p-1} (4 - w^j - w^-j - w^{jq} - w^{-jq}) in F_l, l prime, l = 1 mod p,
// w a primitive p-th root of unity in F_l. Distinct residues => distinct tau => distinct Tutte polys.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
bool isprime(u64 n){if(n<2)return false;for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=powm(a,d,n);if(x==1||x==n-1)continue;bool ok=false;
  for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=true;break;}} if(!ok)return false;} return true;}
vector<u64> primefac(u64 n){vector<u64> f;for(u64 d=2;d*d<=n;d++)if(n%d==0){f.push_back(d);while(n%d==0)n/=d;}if(n>1)f.push_back(n);return f;}
struct Field{u64 l; vector<u64> w;};
Field mk(u64 p,u64 start){Field F; u64 k=start/p; while(true){u64 l=k*p+1; if(isprime(l)){F.l=l;break;} k++;}
 auto pf=primefac(p); u64 om=0; for(u64 g=2;;g++){om=powm(g,(F.l-1)/p,F.l); bool ok=om!=1; for(u64 r:pf) if(powm(om,p/r,F.l)==1) ok=false; if(ok)break;}
 F.w.resize(p); u64 x=1; vector<u64> pw(p); for(u64 j=0;j<p;j++){pw[j]=x;x=mulm(x,om,F.l);}
 for(u64 j=0;j<p;j++) F.w[j]=(pw[j]+pw[(p-j)%p])%F.l; return F;}
u64 tauval(const Field&F,u64 p,u64 q){u64 l=F.l,r=1;for(u64 j=1;j<p;j++){u64 t=(4+2*l-F.w[j]-F.w[(j*q)%p])%l; r=mulm(r,t,l);}return r;}
int main(int argc,char**argv){u64 P0=atoll(argv[1]),P1=atoll(argv[2]); long long orbits=0,ties=0;
 for(u64 p=P0;p<P1;p++){ vector<u64> reps; for(u64 q=1;q<p;q++){ if(std::gcd(q,p)!=1)continue; u64 qi=0;
   // inverse
   long long a=q,b=p,x0=1,x1=0; while(b){long long t=a/b; a-=t*b; swap(a,b); x0-=t*x1; swap(x0,x1);} qi=((x0%(long long)p)+p)%p;
   u64 m=min(min(q,p-q),min(qi,p-qi)); if(m==q) reps.push_back(q);}
  Field F=mk(p,1ULL<<61); map<u64,vector<u64>> G; for(u64 q:reps) G[tauval(F,p,q)].push_back(q);
  orbits+=reps.size();
  for(auto&kv:G) if(kv.second.size()>1){ Field F2=mk(p,(1ULL<<60)+12345); map<u64,vector<u64>> H; for(u64 q:kv.second) H[tauval(F2,p,q)].push_back(q);
    for(auto&h:H) if(h.second.size()>1){ties++; printf("TIE p=%llu:",p); for(u64 q:h.second)printf(" %llu",q); printf("\n");}}
 }
 printf("range [%llu,%llu): orbits %lld, unresolved ties %lld\n",P0,P1,orbits,ties);}
