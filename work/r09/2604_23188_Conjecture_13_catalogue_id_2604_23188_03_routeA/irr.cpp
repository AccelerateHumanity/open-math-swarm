// words with >=R runs whose excess E=sq-F is smaller than that of every proper factor with >=R0 runs
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int F(int a){return (a+2)/4;}
int main(int c,char**v){int N=atoi(v[1]),R0=atoi(v[2]);
 // E table per length: signed char; minE[len][word]= min E over all factors (incl itself) with >=R0 runs
 vector<signed char> pm; vector<unsigned char> dummy;
 // sq recomputed per word through set of (len,word)
 vector<signed char> prev;
 for(int n=1;n<=N;n++){ vector<signed char> cur(1u<<n,100); map<int,long> cnt; map<int,vector<U>> ex; int maxr=0;
  #pragma omp parallel for schedule(dynamic,4096) num_threads(3)
  for(U w=0;w<(1u<<n);w++){ int r=1+__builtin_popcount((w^(w>>1))&((1u<<(n-1))-1)); if(r<R0)continue;
    int m=100; m=min(prev[w>>1],prev[w&((1u<<(n-1))-1)]);
    int s=0; for(int h=1;2*h<=n;h++){ U seen[64];int k=0; U mk=(1u<<h)-1,mm=(h==16)?~0u:(1u<<(2*h))-1; for(int i=0;i+2*h<=n;i++){U x=w>>i; if(__builtin_popcount(x&mk)==__builtin_popcount((x>>h)&mk)){x&=mm;bool f=0;for(int q=0;q<k;q++)if(seen[q]==x)f=1; if(!f)seen[k++]=x;}} s+=k;}
    int B=__builtin_popcount(w); int E=s-F(B)-F(n-B);
    cur[w]=min(m,E);
    if(E<m && r>R0 && m<100){
      #pragma omp critical
      { cnt[r]++; if(ex[r].size()<4)ex[r].push_back(w);} } }
  prev=cur; printf("n=%d:",n); for(auto&p:cnt){printf(" r%d:%ld[",p.first,p.second); U w=ex[p.first][0]; for(int i=0;i<n;){int j=i;while(j<n&&((w>>j)&1)==((w>>i)&1))j++;printf("%d ",j-i);i=j;}printf("]");} puts("");fflush(stdout);
 }}
