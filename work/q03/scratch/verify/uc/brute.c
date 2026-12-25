// brute force from definition: all odd a<=b, a,b>1, ab<=N, condition 2(a+1)(b+1) | (a+b)^2+(ab+1)^2
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  long long N=atoll(argv[1]);
  unsigned char *cnt=calloc(N+1,1);
  long long total=0;
  for(long long a=3;a*a<=N;a+=2) for(long long b=a;a*b<=N;b+=2){
    u128 A=a,B=b; u128 num=(A+B)*(A+B)+(A*B+1)*(A*B+1); u128 den=2*(A+1)*(B+1);
    if(num%den==0){ long long n=a*b; cnt[n]++; total++; if(cnt[n]>1) printf("DUP n=%lld a=%lld b=%lld\n",n,a,b);
      if(argc>2) printf("%lld %lld %lld\n",n,a,b);}
  }
  printf("total pairs %lld\n",total);
}
