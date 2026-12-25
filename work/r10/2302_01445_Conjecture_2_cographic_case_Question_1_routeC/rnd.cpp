// random binary matroid [I|R], R invertible, of rank r; exhaustive DFS for an alternating covering path.
// U_k = set of sums of stable subsets of the first k path elements: U_k = U_{k-1} | (U_{k-2}+c_k); need c_k not in U_{k-2}.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<u64> BS;
int r,W; vector<int> col; mt19937_64 rng; u64 nodes,limit_; int best;
static const u64 M[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0xffffffffull};
vector<BS> U; 
static inline u64 px(u64 x,int c){for(int i=0;i<6;i++)if(c>>i&1)x=((x&M[i])<<(1<<i))|((x>>(1<<i))&M[i]);return x;}
int seq[64];
int dfs(int k,u64 used,int side){ // U[k] corresponds to first k elements (U[0]={0}), U index shifted by1: U[0]=before
  if(++nodes>limit_)return -1; best=max(best,k);
  if(k==2*r)return 1;
  const BS&A=U[k]; const BS&B=U[k?k-1:0]; // U[k]=U_k ; U_{-1}=U_0={0}
  // forward check: every unused element must be outside U_{k-1} (it will be placed at position>=k+1), all but one outside U_k
  int bad=0,forced=-1;
  for(int v=0;v<2*r;v++)if(!(used>>v&1)){int c=col[v]; if(B[c>>6]>>(c&63)&1)return 0; if(A[c>>6]>>(c&63)&1){bad++;forced=v;}}
  if(bad>1)return 0;
  int off=side?r:0; int ord[32];int m=0;for(int i=0;i<r;i++)if(!(used>>(i+off)&1))ord[m++]=i+off;
  if(bad==1){ if((forced>=r)!=(side==1))return 0; ord[0]=forced;m=1;}
  for(int i=m-1;i>0;i--)swap(ord[i],ord[rng()%(i+1)]);
  for(int i=0;i<m;i++){int c=col[ord[i]];BS&N=U[k+1];int h=c>>6,l=c&63;for(int w=0;w<W;w++)N[w]=A[w]|px(B[w^h],l);
    seq[k]=ord[i];int t=dfs(k+1,used|1ull<<ord[i],side^1);if(t)return t;}
  return 0;}
int solve(){W=max(1,(1<<r)>>6);U.assign(2*r+1,BS(W,0));U[0][0]=1;nodes=0;best=0;for(int s=0;s<2;s++){int t=dfs(0,0,s);if(t)return t;}return 0;}
bool inv(vector<int> v){int rk=0;for(int b=0;b<r;b++){int p=-1;for(int i=rk;i<r;i++)if(v[i]>>b&1){p=i;break;}if(p<0)return false;swap(v[p],v[rk]);for(int i=0;i<r;i++)if(i!=rk&&(v[i]>>b&1))v[i]^=v[rk];rk++;}return true;}
int main(int c,char**a){r=atoi(a[1]);int T=atoi(a[2]);rng.seed(atoi(a[3]));limit_=atof(a[4]);int y=0,n=0,u=0;double tot=0;
 for(int t=0;t<T;t++){col.assign(2*r,0);for(int i=0;i<r;i++)col[i]=1<<i;vector<int>v(r);do{for(auto&x:v)x=rng()%(1<<r);}while(!inv(v));for(int i=0;i<r;i++)col[r+i]=v[i];
  int s=solve();tot+=nodes;if(s==1)y++;else if(s==0){n++;printf("NO r=%d nodes=%llu best=%d:",r,nodes,best);for(int x:v)printf(" %d",x);puts("");}else u++;fflush(stdout);}
 printf("r=%d yes=%d no=%d unk=%d avgnodes=%g\n",r,y,n,u,tot/T);}
