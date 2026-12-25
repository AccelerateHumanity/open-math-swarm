// Crystals n<=X: F1 n1(k)=(2k-1)(2k^2-4k+1), k>=3 [k=3 gives 35]; F2 n2(m)=(2m^2-1)(2(m+1)^2-1), m>=2 (k=4 chain u_j=j^2);
// F3 (2u_m-1)(2u_{m+1}-1) for k>=5, m>=2.  Check pairwise disjointness and no dups in F3.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static u128 X;
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
static u128 n1(u128 k){return (2*k-1)*(2*k*k-4*k+1);}
static u128 n2(u128 m){return (2*m*m-1)*(2*(m+1)*(m+1)-1);}
static int is1(u128 n){ long double e=cbrtl((long double)n/4.0L); u128 k=(u128)e; if(k<3)k=3;
  while(k>3 && n1(k)>n) k--; while(n1(k)<n) k++; return n1(k)==n;}
static int is2(u128 n){ long double e=sqrtl(sqrtl((long double)n/4.0L)); u128 m=(u128)e; if(m<2)m=2;
  while(m>2 && n2(m)>n) m--; while(n2(m)<n) m++; return n2(m)==n;}
int main(int argc,char**argv){
  int E=atoi(argv[1]); X=1; for(int i=0;i<E;i++) X*=10;
  size_t cap=1<<20,cnt=0; u128*v=malloc(cap*sizeof(u128));
  for(u128 k=5;;k++){
    u128 a=1,b=k; int m=0; int any=0;
    while(1){ if(b > X/k) break; u128 c=(k-2)*b+2-a; a=b;b=c; m++;
      u128 A=2*a-1,B=2*b-1; if(B> X || A > X/B) break;
      if(m>=2){ if(cnt==cap){cap*=2;v=realloc(v,cap*sizeof(u128));} v[cnt++]=A*B; any=1;}
    }
    if(!any) break;
  }
  qsort(v,cnt,sizeof(u128),cmp);
  long dup=0,h1=0,h2=0; for(size_t i=0;i<cnt;i++){ if(i&&v[i]==v[i-1])dup++; if(is1(v[i]))h1++; if(is2(v[i]))h2++;}
  long h12=0; unsigned long long M=0;
  for(u128 m=3;;m++){ u128 n=n2(m); if(n>X)break; M=(unsigned long long)m; if(is1(n)){h12++;} }
  long bad=0; for(u128 k=3;k<200000;k++) if(!is1(n1(k)))bad++; for(u128 m=2;m<200000;m++) if(!is2(n2(m)))bad++;
  printf("X=1e%d |F3|=%zu F3dups=%ld F3^F1=%ld F3^F2=%ld F2^F1=%ld (F2 m<=%llu) sanity_bad=%ld\n",E,cnt,dup,h1,h2,h12,M,bad);
}
