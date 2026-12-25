// Catch-Up solver. State at start of a turn: remaining set R (bit x-1 = counter x), gap g>=0 of mover.
// ge(R,g,t): can mover force final (mover-opp) >= t ; t=0 (nonloss) or t=1 (win).
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
static vector<u64> T; static u64 M; static u64 nodes=0;
static inline u64 hsh(u64 k){k*=0x9E3779B97F4A7C15ull;k^=k>>29;k*=0xBF58476D1CE4E5B9ull;return k^(k>>32);}
static int sumtab[4][256];
static inline int S(u32 R){return sumtab[0][R&255]+sumtab[1][R>>8&255]+sumtab[2][R>>16&255]+sumtab[3][R>>24];}
struct Mv{u32 R;int g;int k;};
bool ge(u32 R,int g,int t);
static void gen(u32 R,int g,u32 avail,int cur,vector<Mv>&v,int maxbit){
  // choose the set in decreasing order; first element = max; need sum-max<g, sum>=g
  // cur = sum excluding max
}
static void rec(u32 R0,u32 taken,u32 below,int mx,int rest,int g,vector<Mv>&v){
  // rest = sum(taken)-mx < g (or taken={mx})
  if(mx+rest>=g) v.push_back({R0&~taken,mx+rest-g,0});
  for(u32 b=below;b;){int i=31-__builtin_clz(b);b&=~(1u<<i);
    if(rest+i+1<g) rec(R0,taken|1u<<i,b,mx,rest+i+1,g,v);}
}
bool ge(u32 R,int g,int t){
  int s=S(R);
  if(R==0) return -g>=t;
  if(s<g) return false;           // mover loses
  if(s==g) return t==0;           // must take everything: draw
  u64 key=((u64)R<<6|(u64)g)<<1|t; key=key<<2|2; // low bit result, bit1 valid
  u64&e=T[hsh(key)&M]; if((e&~1ull)==key) return e&1;
  nodes++;
  vector<Mv> v; bool res=false;
  if(g==0){for(u32 b=R;b;b&=b-1){int i=__builtin_ctz(b);v.push_back({R&~(1u<<i),i+1,0});}}
  else for(u32 b=R;b;){int i=31-__builtin_clz(b);b&=~(1u<<i);rec(R,1u<<i,b,i+1,0,g,v);}
  // opponent then to move with gap m.g; want opp cannot reach >= 1-t
  for(auto&m:v){int s2=S(m.R); if(s2<m.g){res=true;break;} if(s2==m.g){if(t==0){res=true;break;} m.k=1<<20;}
    else m.k=__builtin_popcount(m.R)*4 - m.g*(1);}
  if(!res){ // probe the table first
    for(auto&m:v){u64 k=(((u64)m.R<<6|(u64)m.g)<<1|(1-t))<<2|2; u64 x=T[hsh(k)&M]; if((x&~1ull)==k){ if(!(x&1)){res=true;break;} m.k=1<<20;}}
  }
  if(!res){ sort(v.begin(),v.end(),[](const Mv&a,const Mv&b){return a.k<b.k;});
    for(auto&m:v){ if(m.k==1<<20)break; if(!ge(m.R,m.g,1-t)){res=true;break;}}}
  T[hsh(key)&M]=key|res; return res;
}
// value-only driver: for each opening x tests whether P2 has a nonloss, resumable by range of x;
// and tests whether some opening is a nonloss for P1 (opening 1 first). Usage: value N lg x_from x_to
int main(int c,char**a){int N=atoi(a[1]),lg=atoi(a[2]),lo=atoi(a[3]),hi=atoi(a[4]);
  for(int b=0;b<4;b++)for(int m=0;m<256;m++){int s=0;for(int i=0;i<8;i++)if(m>>i&1)s+=8*b+i+1;sumtab[b][m]=s;}
  T.assign(1ull<<lg,0);M=(1ull<<lg)-1; u32 F=(1u<<N)-1; auto t0=clock();
  for(int x=lo;x<=hi;x++){ if(x==0){printf("N=%d opening 1: P2 can win=%d",N,(int)ge(F&~1u,1,1));}
    else printf("N=%d opening %d: P2 can avoid loss=%d",N,x,(int)ge(F&~(1u<<(x-1)),x,0));
    printf(" nodes=%llu t=%.0f\n",(unsigned long long)nodes,(clock()-t0)/1e6);fflush(stdout);}
}
