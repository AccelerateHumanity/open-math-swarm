// Library of indecomposable weighted posets: mask of ideal sizes -> max number of ideals.
// usage: lib maxElems T_for_each(k=2..)   output: len mask N poset weights
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
int K,T[10];
struct Rec{int N;int k;array<unsigned char,8> dn;array<unsigned char,8> w;};
unordered_map<u32,Rec> best;
set<vector<int>> seen;
vector<int> canon(const vector<int>&dn,int k){ // brute canonical form over permutations
  vector<int>p(k);iota(p.begin(),p.end(),0);vector<int>b;
  do{vector<int>r(k);for(int i=0;i<k;i++){int m=0;for(int j=0;j<k;j++)if(dn[i]>>j&1)m|=1<<p[j];r[p[i]]=m;}
     if(b.empty()||r<b)b=r;}while(next_permutation(p.begin(),p.end()));return b;}
void run(const vector<int>&dn,int k){
  // indecomposable: no proper ideal I with all I below complement
  vector<int> id;for(int s=0;s<1<<k;s++){bool ok=1;for(int i=0;i<k&&ok;i++)if(s>>i&1&&(dn[i]&~s))ok=0;if(ok)id.push_back(s);}
  for(int s:id)if(s&&s!=(1<<k)-1){bool all=1;for(int i=0;i<k&&all;i++)if(!(s>>i&1)&&(s&~dn[i]))all=0;if(all)return;}
  int N=id.size();vector<int>w(k);vector<int>sum(1<<k);
  function<void(int,int)>rec=[&](int i,int left){
    if(i==k){u32 m=0;for(int s:id)m|=1u<<sum[s];
      if(__builtin_popcount(m)>=N)return;
      auto it=best.find(m);if(it==best.end()||it->second.N<N){Rec r;r.N=N;r.k=k;for(int j=0;j<k;j++){r.dn[j]=dn[j];r.w[j]=w[j];}best[m]=r;}return;}
    for(int x=1;x<=left-(k-1-i);x++){w[i]=x;for(int s=0;s<1<<i;s++)sum[s|1<<i]=sum[s]+x;rec(i+1,left-x);}
  };rec(0,T[k]);}
void gen(vector<int>&dn,int k,int target){
  if(k==target){auto c=dn; if(k<=7){c=canon(dn,k);if(!seen.insert(c).second)return;} run(dn,k);return;}
  for(int s=0;s<1<<k;s++){bool ok=1;for(int i=0;i<k&&ok;i++)if(s>>i&1&&(dn[i]&~s))ok=0;if(!ok)continue;dn.push_back(s);gen(dn,k+1,target);dn.pop_back();}}
int main(int c,char**v){K=c-1;for(int k=2;k<=K;k++)T[k]=atoi(v[k]);T[1]=0;
  for(int k=2;k<=K;k++){seen.clear();vector<int>d;gen(d,0,k);fprintf(stderr,"k=%d posets %zu masks %zu\n",k,seen.size(),best.size());}
  // prune: process by length, popcount
  vector<pair<u32,Rec>> a(best.begin(),best.end());
  auto len=[](u32 m){return 31-__builtin_clz(m);};
  sort(a.begin(),a.end(),[&](auto&x,auto&y){int p=len(x.first),q=len(y.first);if(p!=q)return p<q;p=__builtin_popcount(x.first);q=__builtin_popcount(y.first);if(p!=q)return p<q;return x.second.N>y.second.N;});
  vector<vector<pair<u32,int>>> pcs(32); long kept=0;
  for(auto&pr:a){u32 m=pr.first;int L=len(m);int b[33];
    for(int y=0;y<=L;y++){int B=y?b[y-1]:0; if(m>>y&1){int nb=B+1;for(int l=2;l<=y;l++)if(m>>(y-l)&1){u32 sub=(m>>(y-l))&((2u<<l)-1);int base=y-l?b[y-l-1]:0;if(l<=L)for(auto&q:pcs[l])if(!(q.first&~sub))nb=max(nb,base+q.second);}B=nb;}b[y]=B;}
    if(pr.second.N>b[L]){pcs[L].push_back({m,pr.second.N});kept++;printf("%d %u %d %d",L,m,pr.second.N,pr.second.k);for(int j=0;j<pr.second.k;j++)printf(" %d:%d",pr.second.dn[j],pr.second.w[j]);puts("");}}
  fprintf(stderr,"kept %ld\n",kept);}
