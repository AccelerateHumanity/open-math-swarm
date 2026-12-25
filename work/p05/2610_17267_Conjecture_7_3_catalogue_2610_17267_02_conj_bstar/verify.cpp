// Independent verification of a counterexample to Conjecture 7.3 of arXiv:2610.17267.
// rep(n,a,b): does n = a x + b y with x,y >= 0, gcd(x,y) = 1 ?
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <numeric>
typedef unsigned long long u64;
static inline u64 gcdu(u64 u, u64 v){ while(v){ u64 t=u%v; u=v; v=t;} return u; }
// brute: x from 0 to n/a with (n - a x) % b == 0
bool rep(u64 n, u64 a, u64 b){
  // find x0 in [0,b) with a x0 = n mod b
  u64 x0 = 0; while ((a*x0) % b != n % b) x0++;
  for (u64 x = x0; a*x <= n; x += b){ u64 y = (n - a*x)/b; if (gcdu(x,y)==1) return true; }
  return false;
}
int main(int argc,char**argv){
  u64 a = 1939938ULL, b = 5, c = 23;
  int mode = atoi(argv[1]);
  if (mode==0){
    // c(a,5): smallest c>5 coprime to a
    u64 cc=6; while (std::gcd(cc,a)!=1) cc++; printf("c(a,5)=%llu gcd(a,5)=%llu\n",cc,std::gcd(a,b));
    u64 g5 = 148826202ULL, L = 895859370ULL;
    printf("rep(g5,a,5)=%d  rep(L,a,23)=%d\n", rep(g5,a,b), rep(L,a,c));
    printf("ratio L/g5 = %.6f\n",(double)L/g5);
    // largest non-representable for (a,23) in a window below 2*L as extra info
    return 0;
  }
  // mode 1: check all n in [lo,hi) representable for (a,5); print first failure
  u64 lo = strtoull(argv[2],0,10), hi = strtoull(argv[3],0,10);
  u64 bad=0;
  for (u64 n=lo; n<hi; n++){ if(!rep(n,a,b)){ printf("NONREP %llu\n",n); bad++; if(bad>5) break; } }
  printf("checked [%llu,%llu) bad=%llu\n",lo,hi,bad);
}
