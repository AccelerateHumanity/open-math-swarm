// Conjecture 7.4 for S_m, over all pi not covered by the proved reductions, with first entry congruent to R mod K.
// Skipped pi (their solvability follows from smaller m by Theorems 1, 2, 4): sums, skew sums, adjacent v,v+1,
// pi_1 in {1,m-1,m}, pi_m in {1,2,m}, pi_2=m, pi_{m-1}=1.
#include <bits/stdc++.h>
using namespace std;int m,s[64],p[32];bool u[64],w[32];long long S=0,N=0,F=0,mxn=0,nodes;int R,K;
static inline bool bad(int k){int c=s[k],H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return true;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}return false;}
bool rec(int g){if(g==m-1)return true;nodes++;int t=(s[2*g]+1)/2;for(int d=0;d<2*m;d++){int v=(d&1)?t-(d+1)/2:t+d/2;if(v<1||v>m-1||u[v])continue;s[2*g+1]=2*v;if(bad(2*g+1)||bad(2*g+2))continue;u[v]=1;bool r=rec(g+1);u[v]=0;if(r){s[2*g+1]=2*v;return true;}}return false;}
bool full(){int n=2*m-1;for(int i=0;i<n;i++){int b=s[i],L=-1,Lp=-1,H=1e9,Hp=-1;for(int l=i+1;l<n;l++){int c=s[l];if(c>b){if(c<H){if(L>=0&&Hp>=0&&Lp<Hp)return true;H=c;Hp=l;}}else if(c>L){L=c;Lp=l;}}}return false;}
void gen(int i,int mn,int mx){if(i==m){ // up to the 4 symmetries (inverse, reverse-complement) p[0] may be taken smallest of the 4 images' first entries
  int a1=0,am=0;for(int j=0;j<m;j++){if(p[j]==1)a1=j+1;if(p[j]==m)am=j+1;}if(p[0]>a1||p[0]>m+1-p[m-1]||p[0]>m+1-am){S++;return;}
  for(int j=0;j<m;j++)s[2*j]=2*p[j]-1;N++;nodes=0;if(!rec(0)){F++;printf("NO RHO:");for(int j=0;j<m;j++)printf(" %d",p[j]);puts("");fflush(stdout);}else if(full()){puts("checker disagreement");exit(1);}mxn=max(mxn,nodes);return;}
 for(int x=1;x<=m;x++)if(!w[x]){if(i==0&&(x%K!=R||x==1||x>=m-1))continue;if(i==1&&x==m)continue;if(i==m-2&&x==1)continue;if(i==m-1&&(x<=2||x==m))continue;if(i&&x==p[i-1]+1)continue;
  int a=min(mn,x),b=max(mx,x);if(i<m-1&&(b==i+1||a==m-i))continue;w[x]=1;p[i]=x;gen(i+1,a,b);w[x]=0;}}
int main(int a,char**v){m=atoi(v[1]);R=atoi(v[2]);K=atoi(v[3]);gen(0,99,0);printf("m=%d class %d/%d: %lld permutations tested (%lld more left to a symmetric image), without rho: %lld, max nodes %lld\n",m,R,K,N,S,F,mxn);}
