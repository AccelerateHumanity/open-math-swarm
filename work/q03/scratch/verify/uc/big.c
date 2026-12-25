#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned __int128 u128;
static u128 N;
static u128 F1(u128 k){return (2*k-1)*(2*k*k-4*k+1);}
static u128 F2(u128 j){return (2*j*j-1)*(2*(j+1)*(j+1)-1);}
static int inF1(u128 n){ long double x=(long double)n; u128 k=(u128)cbrtl(x/4.0L); if(k<3)k=3;
  while(k>3 && F1(k)>n) k--; while(F1(k)<n) k++; return F1(k)==n; }
static int inF2(u128 n){ long double x=(long double)n; u128 j=(u128)sqrtl(sqrtl(x/4.0L)); if(j<3)j=3;
  while(j>3 && F2(j)>n) j--; while(F2(j)<n) j++; return F2(j)==n; }
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
static void pr(u128 n){char s[50];int i=49;s[i]=0;do{s[--i]='0'+(int)(n%10);n/=10;}while(n);printf("%s",s+i);}
int main(int argc,char**argv){
  int e=atoi(argv[1]); N=1; for(int i=0;i<e;i++) N*=10;
  size_t cap=1<<20,cnt=0; u128*G=malloc(cap*16);
  long long kmax=0;
  for(u128 k=5;;k++){
    u128 p=1,q=k; int m=1; int any=0;
    while(1){ u128 r=(k-2)*q+2-p; p=q;q=r;m++; // pair (u_m,u_{m+1}) = (p,q), m>=2
      if((2*q-1) > N/(2*p-1)) break; u128 n=(2*p-1)*(2*q-1); if(n>N) break; if(m==2) continue; any=1;
      if(cnt==cap){cap*=2;G=realloc(G,cap*16);} G[cnt++]=n; }
    if(!any){kmax=(long long)k;break;}
  }
  printf("G values (k>=5,m>=2): %zu, stop k=%lld\n",cnt,kmax);
  qsort(G,cnt,16,cmp); long dup=0;
  for(size_t i=1;i<cnt;i++) if(G[i]==G[i-1]){dup++;printf("GDUP ");pr(G[i]);printf("\n");}
  long c1=0,c2=0;
  for(size_t i=0;i<cnt;i++){ if(inF1(G[i])){c1++;printf("G=F1 ");pr(G[i]);printf("\n");}
    if(inF2(G[i])){c2++;printf("G=F2 ");pr(G[i]);printf("\n");} if(G[i]==35){printf("G=35\n");}}
  // sanity of inversion
  for(u128 k=3;k<2000000;k++){ if(!inF1(F1(k))||inF1(F1(k)+1)){printf("inv1 fail\n");return 1;} }
  for(u128 j=3;j<2000000;j++){ if(!inF2(F2(j))||inF2(F2(j)+1)){printf("inv2 fail\n");return 1;} }
  long c3=0; u128 j; for(j=3;F2(j)<=N;j++){ if(inF1(F2(j))){c3++;printf("F2=F1 j=");pr(j);printf("\n");} }
  printf("F2 checked j<");pr(j);printf("\n");
  // sanity of the inversion near the top
  u128 kt=(u128)cbrtl((long double)N/4.0L); for(u128 k=kt-1000;k<kt+10;k++) if(!inF1(F1(k))){printf("top inv fail\n");}
  printf("dups=%ld G~F1=%ld G~F2=%ld F2~F1=%ld\n",dup,c1,c2,c3);
}
