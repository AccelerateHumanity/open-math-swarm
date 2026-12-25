// two-set: all pairs (C,R), |C|=|R|, 0 in both. count, and pairs with C!=R, C!=-R, also dropping |C|=|R|
#include <cstdio>
#include <cstdlib>
typedef unsigned u;int e;u F;
u rot(u s,int k){k=((k%e)+e)%e;return k?((s<<k)|(s>>(e-k)))&F:s;}
int main(int c,char**v){for(e=2;e<=atoi(v[1]);e++){F=(1u<<e)-1;long n=0,x=0,q=0;int sh=0;
for(u C=1;C<=F;C+=2)for(u R=1;R<=F;R+=2){u I=C&R;bool ok=true;u NR=0;for(u r=R;r;r&=r-1)NR|=1u<<((e-__builtin_ctz(r))%e);u J=C&NR;u NC=0;for(u r=C;r;r&=r-1)NC|=1u<<((e-__builtin_ctz(r))%e);
 for(u r=R;r&&ok;r&=r-1){int k=__builtin_ctz(r);if(C&~(rot(I,-k)|rot(J,k)))ok=false;}
 if(!ok)continue; n++; if(C!=R&&C!=NR){if(__builtin_popcount(C)==__builtin_popcount(R))x++;else{q++;if(sh++<4){printf(" uneq e=%d C=%x R=%x\n",e,C,R);}}}}
printf("e=%d n=%ld eqsize-exc=%ld uneq=%ld\n",e,n,x,q);}}
