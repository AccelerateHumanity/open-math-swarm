// Random chains of inverse pivots to order N; at each step keep, among a sample of children, the one with the fewest holes (counted up to a cap): adversarial search.
#include "atu.h"
int main(int c,char**v){int N=atoi(v[1]);double tl=atof(v[2]);mt19937_64 g(atoi(v[3]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 map<int,long> tested,mn;Holes h;long chains=0;
 while(el()<tl){chains++;M A;A.n=2;A.a[0][0]=A.a[0][1]=A.a[1][0]=1;A.a[1][1]=-1;int mode=g()%3;
  for(int n=3;n<=N&&el()<tl;n++){vector<M> ch;int want=n<=8?12:3;extend(A,[&](const M&X){ch.push_back(X);return (int)ch.size()<want;},&g);
   long best=1e18;M arg;for(auto&X:ch){M B;if(!inv2(X,B)){puts("inv?");return 1;}long cap=n<=7?100000:n<=9?1500:1;long k=h.run(B,cap);tested[n]++;if(!k){printf("COUNTEREXAMPLE ");pr(X);fflush(stdout);}
     if(!mn.count(n)||k<mn[n])mn[n]=k;long key=mode?k:g()%1000;if(key<best){best=key;arg=X;}}
   A=arg;}}
 printf("chains %ld\n",chains);for(auto&p:tested)printf("order %d tested %ld min holes (capped) %ld\n",p.first,p.second,mn[p.first]);}
