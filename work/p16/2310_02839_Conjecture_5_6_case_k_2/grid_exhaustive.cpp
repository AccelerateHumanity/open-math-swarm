// Exact check: for EVERY nonempty subset S of a 25-point grid {c0..c4}^2 (integer coordinates, side s=c4),
// computes the minimum Hamiltonian path cost by dynamic programming; reports the maximum of f(S) versus 3 s^2.
// Integer arithmetic, saturating at 255 (needs 3 s^2 < 255). Usage: ./grid c1 c2 c3 s
#include <immintrin.h>
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
int main(int c,char**v){int g[5]={0,atoi(v[1]),atoi(v[2]),atoi(v[3]),atoi(v[4])},s=g[4];const int n=25;
 int X[25],Y[25];for(int i=0;i<n;i++)X[i]=g[i/5],Y[i]=g[i%5];
 alignas(32) u8 D[25][32];memset(D,255,sizeof D);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)D[i][j]=min(255,(X[i]-X[j])*(X[i]-X[j])+(Y[i]-Y[j])*(Y[i]-Y[j]));
 size_t N=size_t(1)<<n;u8*dp=(u8*)aligned_alloc(32,N*32);memset(dp,255,N*32);
 auto hmin=[](__m256i a){__m128i b=_mm_min_epu8(_mm256_castsi256_si128(a),_mm256_extracti128_si256(a,1));
  b=_mm_min_epu8(b,_mm_srli_epi16(b,8));return (int)(_mm_extract_epi16(_mm_minpos_epu16(_mm_and_si128(b,_mm_set1_epi16(255))),0));};
 map<int,long> top;vector<int> best(26,0);vector<unsigned> arg(26,0);
 for(size_t m=1;m<N;m++){u8*r=dp+32*m;int k=__builtin_popcountll(m);
  if(k==1){r[__builtin_ctzll(m)]=0;continue;}
  for(size_t t=m;t;t&=t-1){int j=__builtin_ctzll(t);
   r[j]=hmin(_mm256_adds_epu8(_mm256_load_si256((__m256i*)(dp+32*(m^(size_t(1)<<j)))),_mm256_load_si256((__m256i*)D[j])));}
  int f=hmin(_mm256_load_si256((__m256i*)r));if(f>best[k]){best[k]=f;arg[k]=m;}if(f>=3*s*s)top[f]++;}
 printf("grid 0 %d %d %d %d: bound 3s^2=%d\n",g[1],g[2],g[3],s,3*s*s);
 for(int k=2;k<=n;k++)printf("|S|=%d max f/s^2=%.4f\n",k,best[k]/double(s*s));
 for(auto&p:top)printf("value %d attained by %ld subsets\n",p.first,p.second);}
