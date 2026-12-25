// Li-Zhou-Fujita-Mao removable matching; k=min(kappa,delta-1), reads graph6
#include <bits/stdc++.h>
using namespace std;int n;int N[16];
bool con(int A,int*M){int s=A&-A,f=s;while(f){int v=__builtin_ctz(f);f&=f-1;int w=M[v]&A&~s;s|=w;f|=w;}return s==A;}
bool kc(int k,int*M){if(n<k+1)return 0;int F=(1<<n)-1;for(int X=0;X<=F;X++)if(__builtin_popcount(X)==k-1&&!con(F&~X,M))return 0;return 1;}
int k,S;bool rec(int v,int used,int c,int*M){if(c==S)return kc(k,M);if(v>=n)return 0;if(rec(v+1,used,c,M))return 1;if(used>>v&1)return 0;for(int w=N[v]&~used&~((2<<v)-1);w;w&=w-1){int j=__builtin_ctz(w);M[v]^=1<<j;M[j]^=1<<v;bool r=__builtin_popcount(M[v])>=k&&__builtin_popcount(M[j])>=k&&rec(v+1,used|1<<v|1<<j,c+1,M);M[v]^=1<<j;M[j]^=1<<v;if(r)return 1;}return 0;}
int main(){string s;long t=0,b=0;while(getline(cin,s)){n=s[0]-63;fill(N,N+16,0);int q=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,q++)if((s[1+q/6]-63)>>(5-q%6)&1)N[i]|=1<<j,N[j]|=1<<i;
 int d=99;for(int i=0;i<n;i++)d=min(d,__builtin_popcount(N[i]));S=(d+2)/2;int K=1;while(K<d-1&&kc(K+1,N))K++;if(K<2)continue;k=K;t++;int M[16];copy(N,N+16,M);if(!rec(0,0,0,M)){b++;printf("BAD k=%d delta=%d n=%d %s\n",k,d,n,s.c_str());}}
 printf("tested %ld bad %ld\n",t,b);}
