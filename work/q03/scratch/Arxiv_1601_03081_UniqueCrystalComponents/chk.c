// All crystals n<X are n(k,m)=(2u_m-1)(2u_{m+1}-1), u_0=1,u_1=k,u_{j+1}=(k-2)u_j+2-u_{j-1}, k>=4,m>=1; plus 35.
// Check no duplicates. m>=2 values collected+sorted; m=1 values n1(k)=(2k-1)(2k^2-4k+1) tested by inversion.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static u128 X;
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
static u128 n1(u128 k){return (2*k-1)*(2*k*k-4*k+1);}
static int ism1(u128 n){ // is n = n1(k) for some k>=3 ?
  long double e=cbrtl((long double)n/4.0L); u128 k=(u128)e; if(k<3)k=3;
  while(k>3 && n1(k)>n) k--; while(n1(k)<n) k++; return n1(k)==n;}
int main(int argc,char**argv){
  int E=atoi(argv[1]); X=1; for(int i=0;i<E;i++) X*=10;
  size_t cap=1<<20,cnt=0; u128*v=malloc(cap*sizeof(u128));
  for(u128 k=4;;k++){
    u128 a=1,b=k; int m=0; int any=0;
    while(1){ if(b > X/k) break; u128 c=(k-2)*b+2-a; a=b;b=c; m++; // pair (u_m,u_{m+1}) = (a,b), m>=1
      u128 A=2*a-1,B=2*b-1; if(B> X || A > X/B) break;
      if(m>=2){ if(cnt==cap){cap*=2;v=realloc(v,cap*sizeof(u128));} v[cnt++]=A*B; any=1;}
    }
    if(!any) break;
  }
  qsort(v,cnt,sizeof(u128),cmp);
  long dup=0,hit=0; for(size_t i=0;i<cnt;i++){ if(i&&v[i]==v[i-1])dup++; if(ism1(v[i]))hit++; if(v[i]==35)hit++;}
  printf("X=1e%d m>=2 values=%zu dups=%ld collisions_with_m1=%ld\n",E,cnt,dup,hit);
  // sanity: ism1 on true m1 values
  long bad=0; for(u128 k=3;k<100000;k++) if(!ism1(n1(k)))bad++; printf("sanity bad=%ld\n",bad);
}
