// Referee check: (a,b) with a=1939938.
// mode s: single checks; mode r LO HI: verify every n in [LO,HI) representable for (a,5)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
typedef unsigned long long u64;
static const u64 A=1939938ULL;
static inline u64 g(u64 x,u64 y){while(y){u64 r=x%y;x=y;y=r;}return x;}
// returns true if n = A x + b y with gcd(x,y)=1, x,y>=0
bool rep(u64 n,u64 b){
  for(u64 x=0; x*A<=n; x++){ u64 r=n-x*A; if(r%b) continue; u64 y=r/b; if(g(x,y)==1) return true;}
  return false;
}
int main(int argc,char**argv){
  if(argv[1][0]=='s'){
    u64 c=6; while(g(c,A)!=1) c++; printf("c(a,5)=%llu gcd(a,5)=%llu\n",c,g(A,5));
    printf("rep(148826202,5)=%d rep(895859370,23)=%d\n",rep(148826202ULL,5),rep(895859370ULL,23));
    // paper sanity: g(5,7)=156 brute
    for(u64 bb=7;bb<8;bb++){ u64 last=0; for(u64 n=1;n<5000;n++){ bool ok=false; for(u64 x=0;5*x<=n;x++){u64 r=n-5*x; if(r%bb)continue; if(g(x,r/bb)==1){ok=true;break;}} if(!ok) last=n;} printf("g(5,7)=%llu\n",last);}
    return 0;
  }
  u64 lo=strtoull(argv[2],0,10), hi=strtoull(argv[3],0,10);
  // for b=5: x ≡ 2n (mod 5) since A≡3, 3^{-1}=2
  u64 bad=0, maxt=0;
  for(u64 n=lo;n<hi;n++){
    u64 x=(2*(n%5))%5; bool ok=false; u64 t=0;
    for(; x*A<=n; x+=5,t++){ u64 y=(n-x*A)/5; if(g(y,x)==1){ok=true;break;} }
    if(!ok){bad++; if(bad<20) printf("BAD %llu\n",n);} else if(t>maxt) maxt=t;
  }
  printf("range [%llu,%llu) bad=%llu maxt=%llu\n",lo,hi,bad,maxt);
}
