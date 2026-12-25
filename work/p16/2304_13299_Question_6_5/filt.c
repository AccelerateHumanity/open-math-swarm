// read graph6 (n<=16) from stdin; print those connected graphs that are unmixed
// (c(S)=|S|+1 for every cut set S) and not traceable.
#include <stdio.h>
#include <string.h>
#include <stdint.h>
static int n; static uint32_t adj[32];
static int comps(uint32_t S){ uint32_t rem=((1u<<n)-1)&~S; int c=0;
  while(rem){ uint32_t f=rem&-rem, fr=f; rem&=~f;
    while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; uint32_t nb=adj[v]&rem; rem&=~nb; fr|=nb; } c++; }
  return c; }
static signed char cc[1<<16];
static int bypop[17][1<<14]; static int cnt[17];
static int traceable(void){ static uint32_t dp[1<<16]; // dp[mask] = set of end vertices
  uint32_t full=(1u<<n)-1; memset(dp,0,sizeof(uint32_t)<<n);
  for(int v=0;v<n;v++) dp[1u<<v]|=1u<<v;
  for(uint32_t m=1;m<=full;m++){ uint32_t e=dp[m]; if(!e) continue; if(m==full) return 1;
    while(e){int v=__builtin_ctz(e); e&=e-1; uint32_t nx=adj[v]&~m;
      while(nx){int w=__builtin_ctz(nx); nx&=nx-1; dp[m|(1u<<w)]|=1u<<w;}}}
  return dp[full]!=0; }
int main(){ char line[256];
  int built=-1;
  while(fgets(line,sizeof line,stdin)){
    int len=strlen(line); while(len&&(line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
    n=line[0]-63; memset(adj,0,sizeof adj);
    int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=1+k/6, bit=5-k%6; k++;
      if((line[byte]-63)>>bit&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    if(built!=n){ memset(cnt,0,sizeof cnt); for(uint32_t S=0;S<(1u<<n);S++){int p=__builtin_popcount(S); bypop[p][cnt[p]++]=S;} built=n; }
    uint32_t full=(1u<<n)-1;
    int ok=1;
    // compute cc by size; check cut sets of size p using cc of size p-1
    cc[0]=comps(0); if(cc[0]!=1) continue;
    for(int p=1;p<n && ok;p++){
      for(int t=0;t<cnt[p];t++){ uint32_t S=bypop[p][t]; cc[S]=comps(S);
        int cut=1; uint32_t s=S; while(s){int v=__builtin_ctz(s); s&=s-1; if(cc[S&~(1u<<v)]>=cc[S]){cut=0;break;}}
        if(cut && cc[S]!=p+1){ok=0;break;} } }
    if(!ok) continue;
    (void)full;
    if(!traceable()) puts(line);
  }
  return 0; }
