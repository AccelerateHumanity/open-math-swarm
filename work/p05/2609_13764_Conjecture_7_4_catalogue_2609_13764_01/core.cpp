// fixed perm p in S_M, subset C of internal column gaps, R of row gaps, |C|=|R|: solvable?
#include <bits/stdc++.h>
using namespace std;int M;
int s[40],n;bool bad(int k){int c=s[k],H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
int p[12],C;bool rec(int i,int R){ // next fixed idx i
 s[n++]=2*p[i]-1;bool r=false;if(!bad(n-1)){if(i==M-1)r=true;else if(!(C>>i&1))r=rec(i+1,R);else for(int v=0;v<M-1&&!r;v++)if(R>>v&1){s[n++]=2*v+2;if(!bad(n-1))r=rec(i+1,R&~(1<<v));n--;}}n--;return r;}
int main(int a,char**v){M=atoi(v[1]);int kmin=atoi(v[2]);iota(p,p+M,1);int F=1<<(M-1);map<int,array<long,2>>T;map<int,int>sh;do{for(C=0;C<F;C++){int k=__builtin_popcount(C);if(k<kmin)continue;for(int R=0;R<F;R++)if(__builtin_popcount(R)==k){n=0;bool r=rec(0,R);T[k][r]++;if(!r&&k==M-2&&sh[k]++<14){for(int i=0;i<M;i++)printf("%d%s",p[i],i<M-1?(C>>i&1?" ":"|"):"");printf("  missing row gap ");for(int q=0;q<M-1;q++)if(!(R>>q&1))printf("%d/%d ",q+1,q+2);puts("");}}}}while(next_permutation(p,p+M));
 for(auto&t:T)printf("M=%d k=%d unsolv %ld solv %ld\n",M,t.first,t.second[0],t.second[1]);}
