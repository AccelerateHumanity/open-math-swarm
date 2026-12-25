// For primes p = 1 mod 2m: Comer colouring by cosets of m-th powers. If X0 sum-free, print min witness count over needed (a,b) for edge colour 0.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){int M=atoi(v[1]);
 for(int m=2;m<=M;m++)for(int p=2*m+1;(double)p<=pow(m,4)+5;p+=2*m){bool pr=true;for(int d=2;d*d<=p;d++)if(p%d==0){pr=false;break;}if(!pr)continue;
  int g=2;for(;;g++){ll x=1;int k=0;do{x=x*g%p;k++;}while(x!=1);if(k==p-1)break;}
  vector<int>col(p,-1);ll x=1;for(int k=0;k<p-1;k++){col[x]=k%m;x=x*g%p;}
  bool sf=true;for(int z=2;z<p&&sf;z++)if(col[z]==0&&col[(1-z+p)%p]==0)sf=false; if(!sf)continue;
  vector<int>N(m*m);for(int z=2;z<p;z++)N[col[z]*m+col[p+1-z]]++;
  int mn=1e9;for(int i=1;i<m*m;i++)mn=min(mn,N[i]);
  if(mn>=1)printf("m=%d p=%d g=%d min_witnesses=%d\n",m,p,g,mn);}}
