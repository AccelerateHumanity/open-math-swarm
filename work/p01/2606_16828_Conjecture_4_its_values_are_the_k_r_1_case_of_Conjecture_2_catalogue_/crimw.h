// CRIM on boundary words. word = bits after a leading marker 1; first letter most significant. trimmed: starts with 0, ends with 1.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
static inline int len(u w){return 63-__builtin_clzll(w);}
static inline u trim(u w){ // delete leading 1s, trailing 0s
  if(w==1) return 1; int t=__builtin_ctzll(w); int L=len(w); if(t>=L) return 1; w>>=t; L-=t;
  while(L>0 && (w>>(L-1)&1)) {L--;} return (1ULL<<L)|(w&((1ULL<<L)-1)); }
static inline u del(u w,int i){ // delete bit i (0=last)
  return trim(((w>>(i+1))<<i)|(w&((1ULL<<i)-1))); }
static vector<uint8_t> TT; static u IX(u w){int L=len(w); return L<2?0:((1ULL<<(L-2))|((w>>1)&((1ULL<<(L-2))-1)));}
struct TabT{ inline int operator[](u w) const {return w==1?0:TT[IX(w)];} } T;
static void build(int N){ TT.assign(1ULL<<(N-1),255);
  for(int L=2;L<=N;L++){ 
#pragma omp parallel for num_threads(3)
  for(u m=0;m<(1ULL<<(L-2));m++){ u w=(1ULL<<L)|(m<<1)|1; u s=0; 
    for(int i=0;i<L;i++){ if(i+1<L && i>0 && ((w>>i&1)==(w>>(i-1)&1))) continue; s|=1ULL<<T[del(w,i)]; }
    TT[IX(w)]=__builtin_ctzll(~s);} }}
static string str(u w){string s; for(int i=len(w)-1;i>=0;i--) s+=char('0'+(w>>i&1)); return s;}
// runs
static void score(u w,int&k,int&L,int&R){ int n=len(w); vector<int>a,b; int i=n-1; while(i>=0){int x=0,y=0; while(i>=0&&!(w>>i&1)){x++;i--;} while(i>=0&&(w>>i&1)){y++;i--;} a.push_back(x);b.push_back(y);} k=a.size(); L=R=0; while(L<k&&a[L]==1&&b[L]%2) L++; while(R<k&&b[k-1-R]==1&&a[k-1-R]%2) R++; }
