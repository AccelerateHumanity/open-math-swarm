// Brute-force check of Lemmas 1-2: c_k(q) = number of edge sets of size k and nullity 1
// in the torus graph G(p,q) (vertices Z/p, edges i~i+1, i~i+q, 2p edges as a multigraph).
#include <bits/stdc++.h>
using namespace std;
int p,K; vector<pair<int,int>> E; int par[256]; long long c1[32];
int fnd(int x){while(par[x]!=x)x=par[x];return x;}
void rec(int start,int k,int nul){
  if(nul==1) c1[k]++;
  if(k==K) return;
  for(int i=start;i<(int)E.size();i++){
    int a=fnd(E[i].first),b=fnd(E[i].second);
    if(a==b){ if(nul==0) rec(i+1,k+1,1); continue; }
    par[a]=b; rec(i+1,k+1,nul); par[a]=a;
  }
}
int main(int argc,char**argv){
  p=atoi(argv[1]); int q=atoi(argv[2]); K=atoi(argv[3]);
  for(int i=0;i<p;i++){E.push_back({i,(i+1)%p});E.push_back({i,(i+q)%p});}
  for(int i=0;i<p;i++)par[i]=i;
  rec(0,0,0);
  for(int k=1;k<=K;k++) printf("%lld ",c1[k]); printf("\n");
}
