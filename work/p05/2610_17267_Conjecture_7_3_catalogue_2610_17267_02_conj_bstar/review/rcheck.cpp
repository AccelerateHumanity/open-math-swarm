// independent review check: representability n = a x + b y, gcd(x,y)=1, x,y>=0
#include <cstdio>
#include <cstdlib>
#include <numeric>
typedef unsigned long long u64;
static u64 A=1939938ULL;
bool rep(u64 n,u64 b){
  for(u64 x=0; A*x<=n; x++){ u64 r=n-A*x; if(r%b) continue; u64 y=r/b; if(std::gcd(x,y)==1) return true; }
  return false;
}
int main(int argc,char**argv){
  int mode=atoi(argv[1]);
  if(mode==0){
    u64 c=6; while(std::gcd(c,A)!=1) c++; printf("c=%llu gcd(a,5)=%llu\n",c,(u64)std::gcd(A,(u64)5));
    printf("rep5(148826202)=%d rep23(895859370)=%d\n",rep(148826202,5),rep(895859370,23));
    // largest nonrep for b=5 below 2e8, and for b=23 below 2e9 starting points
    return 0;
  }
  u64 b=strtoull(argv[2],0,10), lo=strtoull(argv[3],0,10), hi=strtoull(argv[4],0,10);
  u64 last=0,cnt=0;
  for(u64 n=lo;n<hi;n++) if(!rep(n,b)){last=n;cnt++;}
  printf("b=%llu range [%llu,%llu): nonrep count=%llu last=%llu\n",b,lo,hi,cnt,last);
}
