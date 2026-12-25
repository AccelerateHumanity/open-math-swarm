// exact: does S(a,b,C,1) have connected partitions of every type? Enumerate all partitions of n,
// parts decreasing, with 'real' test; first a cheap greedy sufficient test.
#include <bits/stdc++.h>
#define main main2
#include "sieve.cpp"
#undef main
int a,b,C,n; long long cnt=0,badc=0; L cur;
void go(int rem,int mx){
  if(!rem){cnt++; if(!real(cur,a,b,C)){badc++; if(badc<=5){printf("BAD:");for(auto&p:cur)printf(" %d^%d",p.first,p.second);puts("");fflush(stdout);} if(badc>=5)exit(0);} return;}
  if(mx==0)return;
  if(mx==1){cur.push_back({1,rem});go(0,0);cur.pop_back();return;}
  for(int k=rem/mx;k>=1;k--){cur.push_back({mx,k});go(rem-k*mx,mx-1);cur.pop_back();}
  go(rem,mx-1);
}
int main(int c,char**v){a=atoi(v[1]);b=atoi(v[2]);C=atoi(v[3]);n=a+b+C+2;go(n,n);printf("S(%d,%d,%d,1) n=%d partitions=%lld bad=%lld\n",a,b,C,n,cnt,badc);}
