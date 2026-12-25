// enumerate all S in Z/e with x+y in S or (x-y and y-x in S); print asymmetric ones with their symmetric part
#include <cstdio>
#include <cstdlib>
#include <cstdint>
typedef uint32_t u;
int e;
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]);int pr=c>3;
for(e=a;e<=b;e++){u full=(e==32)?~0u:((1u<<e)-1);long n=0,odd=0,as=0,asodd=0;
 for(uint64_t t=1;t<=full;t++){u S=t;bool ok=true;u N=0;
  auto rot=[&](u s,int k){k%=e;return k?((s<<k)|(s>>(e-k)))&full:s;};
  // y fixed: x in S needs x+y in S or x-y in S
  for(u r=S;r&&ok;r&=r-1){int y=__builtin_ctz(r); if(S&~(rot(S,e-y)|rot(S,y)))ok=false;}
  if(!ok)continue;
  for(u r=S;r;r&=r-1){int y=__builtin_ctz(r);N|=1u<<((e-y)%e);}
  n++;int p=__builtin_popcount(S)&1;odd+=p;
  if(N!=S){as++;asodd+=p;if(pr){printf("e=%d A:",e);for(int i=0;i<e;i++)if((S&~N)>>i&1)printf(" %d",i);printf(" | B:");for(int i=0;i<e;i++)if((S&N)>>i&1)printf(" %d",i);puts("");}}
 }
 printf("e=%d solutions=%ld odd=%ld asym=%ld asymodd=%ld\n",e,n,odd,as,asodd);fflush(stdout);}
}
