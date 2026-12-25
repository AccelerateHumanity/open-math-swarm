// Counts sigma-avoiders of [N] by Destop set, by inserting the maximum.  Usage: enum PATTERN N ; prints a hash and total per n; mode compare for two patterns.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int P[4]; int N; vector<vector<uint32_t>> cnt;
// after inserting max as '4' of the pattern; need: new max never plays '4' at a site s where (stuff before) (stuff after) realises the pattern.
int pos4; 
static inline bool siteok(const int*w,int k,int s){
  // check pattern with the maximum at site s: the other three letters, pos4 of them before s
  int q[3],t=0; for(int i=0;i<4;i++) if(P[i]!=4) q[t++]=P[i];
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){
    int a[3]={i,j,l}; int b=0; for(int x:a) b+=x<s; if(b!=pos4) continue;
    if((w[i]<w[j])==(q[0]<q[1])&&(w[i]<w[l])==(q[0]<q[2])&&(w[j]<w[l])==(q[1]<q[2])) return false;}
  return true;}
// ok[] is hereditary: a site s of w is bad => both descendants bad. so maintain bad-mask and only test new triples containing the new max.
void go(int*w,int k,uint32_t okm,uint32_t tops){
  cnt[k][tops]++;
  if(k==N) return;
  if(k==N-1){ // leaves in bulk
    int n=N; for(uint32_t m=okm;m;m&=m-1){int s=__builtin_ctz(m); uint32_t t=tops; if(s>0) t&=~(1u<<(w[s-1]-1)); if(s<k) t|=1u<<(n-1); cnt[N][t]++;} return;}
  int q[3],t=0; for(int i=0;i<4;i++) if(P[i]!=4) q[t++]=P[i];
  for(uint32_t m=okm;m;m&=m-1){int s=__builtin_ctz(m); uint32_t tp=tops; if(s>0) tp&=~(1u<<(w[s-1]-1)); if(s<k) tp|=1u<<k;
    int u[20]; memcpy(u,w,s*4);u[s]=k+1;memcpy(u+s+1,w+s,(k-s)*4);
    uint32_t low=okm&((2u<<s)-1), high=okm>>s<<s; uint32_t ok=low|(high<<1); // site s splits into s, s+1
    // new triples containing max at index s
    int im= q[0]==3?0:q[1]==3?1:2; int K=k+1; bool inc; // relative order of other two
    int o[2],c=0; for(int i=0;i<3;i++) if(i!=im) o[c++]=q[i]; inc=o[0]<o[1];
    for(int i=0;i<K&&ok;i++) if(i!=s) for(int j=i+1;j<K;j++) if(j!=s && (u[i]<u[j])==inc){
      int b=(i<s)+(j<s); if(b!=im) continue; int a[3]={i,j,s}; sort(a,a+3);
      // sites strictly between a[pos4-1]+1 .. a[pos4]
      int lo=pos4?a[pos4-1]+1:0, hi=pos4<3?a[pos4]:K; ok&=~(((2u<<hi)-1)&~((1u<<lo)-1)); }
    go(u,K,ok,tp);}
}
int main(int c,char**v){ N=atoi(v[1]); vector<vector<uint32_t>> base; for(int a=2;a<c;a++){ for(int i=0;i<4;i++){P[i]=v[a][i]-'0'; if(P[i]==4)pos4=i;}
  cnt.assign(N+1,{}); for(int i=0;i<=N;i++) cnt[i].assign(1u<<i,0); int w[20]; go(w,0,1,0);
  if(a==2){base=cnt; for(int i=1;i<=N;i++) printf("%s n=%d total %llu\n",v[a],i,accumulate(cnt[i].begin(),cnt[i].end(),0ULL));}
  else for(int i=1;i<=N;i++){ u64 d=0; for(size_t s=0;s<cnt[i].size();s++) d+=cnt[i][s]!=base[i][s]; printf("%s vs %s n=%d: %llu of %zu sets differ\n",v[a],v[2],i,d,cnt[i].size());} fflush(stdout);} }
