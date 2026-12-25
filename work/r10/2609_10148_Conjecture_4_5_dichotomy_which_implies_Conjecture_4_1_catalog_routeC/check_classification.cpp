// For prime p: all pairs with l>=3, k>=l+3, k+l<=p-1, |A^+B|=k+l-2, B containing {0,1}.
// Checks arXiv:2609.23343 Prop 3.1: each is an endpoint progression (|A+B|=k+l-1) or p=13,(k,l)=(7,4), A+B=Z_p.
// Uses complements: M = set of missing sums, |M|=p-k-l+2; A subset of {a : (a+B\{a}) misses M}.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <tuple>
typedef unsigned u; int p;
int main(int c,char**v){p=atoi(v[1]);u full=(1u<<p)-1;std::map<std::tuple<int,int,int>,long> cnt;
 for(u B=3;B<=full;B+=4){int l=__builtin_popcount(B); if(l<3||2*l+3>p-1)continue;
  u bad[32]; // bad[t] = {a : t-a in B, t-a != a}
  for(int t=0;t<p;t++){bad[t]=0;for(int a=0;a<p;a++){int b=(t-a+p)%p;if((B>>b&1)&&b!=a)bad[t]|=1u<<a;}}
  // choose missing set M by dfs; A must avoid union of bad; |A| = p-l+2-|M|, A = subset of rest
  struct R{int l;u B;u*bad;std::map<std::tuple<int,int,int>,long>&cnt;u full;
   void go(int t,int m,u X){ if(p-__builtin_popcount(X)<l+3)return;
    int k=p-l+2-m; int r=p-__builtin_popcount(X);
    if(m>=3&&k>=l+3&&r>=k){ // A any k-subset of the rest R=full&~X; bound (ANR) forces r==k unless excess
      if(r!=k){printf("bound violated?\n");exit(1);}
      u A=full&~X,S=0;for(int b=0;b<p;b++)if(B>>b&1)S|=((A<<b)|(A>>(p-b)))&full;
      int s=__builtin_popcount(S);cnt[{k,l,s==k+l-1?0:s==p?1:2}]++;}
    for(int q=t;q<p;q++)go(q+1,m+1,X|bad[q]);}}; 
  R{l,B,bad,cnt,full}.go(0,0,0);}
 for(auto&e:cnt)printf("p=%d k=%d l=%d type=%s count=%ld\n",p,std::get<0>(e.first),std::get<1>(e.first),std::get<2>(e.first)==0?"k+l-1":std::get<2>(e.first)==1?"FULL":"COUNTEREXAMPLE",e.second);}
