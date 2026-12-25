/* Rigorous interval enclosure of h_j(n), j=1..J, using directed rounding (round toward -inf).
   upper(x) is obtained as -(lower(-x)). Reports, for each j>=2 and integer m>=2, the
   crossing index n with up(h_j(n-1)) < m < lo(h_j(n)) (certified non-hit), or AMBIGUOUS. */
#include <stdio.h>
#include <stdlib.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON
#define J 6
typedef long double R;
int main(int argc,char**argv){
  unsigned long long N=strtoull(argv[1],0,10);
  fesetround(FE_DOWNWARD);
  volatile R lo[J+1],hi[J+1]; /* h_j bounds, j=1..J */
  volatile R dlo,dhi,t;
  int nextm[J+1]; for(int j=0;j<=J;j++){lo[j]=0;hi[j]=0;nextm[j]=2;}
  R prevhi[J+1];
  for(unsigned long long k=1;k<=N;k++){
    for(int j=1;j<=J;j++) prevhi[j]=hi[j];
    /* D_1 = k ; D_{j+1}=D_j*h_j(k) where h_j(k) includes the term k (computed sequentially) */
    dlo=(R)k; dhi=(R)k;
    for(int j=1;j<=J;j++){
      /* h_j(k) = h_j(k-1) + 1/D_j(k) */
      t = 1.0L/dhi;          /* lower bound of 1/D */
      lo[j] = lo[j] + t;
      t = -((-1.0L)/dlo);    /* upper bound of 1/D */
      hi[j] = -((-hi[j]) - t);
      /* D_{j+1} = D_j * h_j(k) */
      R nlo = dlo*lo[j];
      R nhi = -((-dhi)*hi[j]);
      dlo=nlo; dhi=nhi;
      if(j>=2){
        while(nextm[j] <= hi[j]){
          int m=nextm[j];
          if(prevhi[j] < m && lo[j] > m) printf("j=%d m=%d crossing n=%llu certified: up(h(n-1))=%.15Lf lo(h(n))=%.15Lf width=%.3Le\n",j,m,k,prevhi[j],lo[j],hi[j]-lo[j]);
          else printf("j=%d m=%d n=%llu AMBIGUOUS lo=%.18Lf hi=%.18Lf\n",j,m,k,lo[j],hi[j]);
          fflush(stdout);
          nextm[j]++;
        }
      }
    }
  }
  for(int j=1;j<=J;j++) printf("final N=%llu j=%d h in [%.15Lf, %.15Lf]\n",N,j,lo[j],hi[j]);
}
