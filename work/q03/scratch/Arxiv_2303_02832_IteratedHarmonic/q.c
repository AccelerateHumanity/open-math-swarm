/* h_2 in IEEE binary128 (round to nearest). Prints values around the crossing of 4. */
#include <stdio.h>
#include <stdlib.h>
#include <quadmath.h>
int main(int argc,char**argv){
  unsigned long long N=strtoull(argv[1],0,10), A=strtoull(argv[2],0,10);
  __float128 H=0,S=0,one=1; char b1[64],b2[64];
  for(unsigned long long k=1;k<=N;k++){
    H += one/(__float128)k;
    S += one/((__float128)k*H);
    if(k>=A){ __float128 d=S-4; quadmath_snprintf(b1,64,"%.6Qe",d); quadmath_snprintf(b2,64,"%.20Qf",S); printf("%llu %s %s\n",k,b2,b1);}
  }
  quadmath_snprintf(b2,64,"%.30Qf",S); printf("final %s\n",b2);
}
