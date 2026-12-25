#define main main0
#include "fixedbase.cpp"
#undef main
int main(){int bad=0;for(u64 p=5;p<200000;p+=2) if(isprime(p)&&!polytest(p)) bad++; printf("primes failing=%d\n",bad);
 // also composite non-psp check: count composites passing polytest alone up to 1e5
 int c=0; for(u64 n=9;n<300000;n+=2) if(!isprime(n)&&polytest(n)){c++; printf("poly-only pass %llu fermat=%d\n",n,(int)(powm(2,n-1,n)==1));} printf("composites passing (2) alone: %d\n",c);}
