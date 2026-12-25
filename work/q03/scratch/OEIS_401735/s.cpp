// greedy square-free colouring; T symmetric, full table; D[d][y]=T[y+d][y]
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned char u8;
int main(int c,char**v){ size_t N=atoi(v[1]); vector<u8> T(N*N); 
 vector<size_t> off(N+1); for(size_t d=0;d<N;d++)off[d+1]=off[d]+(N-d); vector<u8> D(off[N]);
 int dm=0; bool have=false; vector<long> cnt(256); vector<char> seen(256,0);
 for(size_t x=0;x<N;x++){ int rowmax=0;
  for(size_t y=0;y<=x;y++){ const u8*a=&T[y*N+(x-y)],*b=&T[x*N],*d=&D[off[x-y]]; // index j=y-s, 0..y-1 : T[y][x-s]=a[j]
   unsigned long long F=0; size_t j=0;
   for(;j+32<=y;j+=32){__m256i A=_mm256_loadu_si256((__m256i*)(a+j)),B=_mm256_loadu_si256((__m256i*)(b+j)),C=_mm256_loadu_si256((__m256i*)(d+j));
    unsigned m=_mm256_movemask_epi8(_mm256_and_si256(_mm256_cmpeq_epi8(A,B),_mm256_cmpeq_epi8(A,C)));
    while(m){F|=1ull<<a[j+__builtin_ctz(m)];m&=m-1;}}
   for(;j<y;j++)if(a[j]==b[j]&&a[j]==d[j])F|=1ull<<a[j];
   int t=__builtin_ctzll(~F); T[x*N+y]=T[y*N+x]=D[off[x-y]+y]=t; cnt[t]++;
   if(!seen[t]){seen[t]=1;printf("first color %d at (%zu,%zu) diagmax(k<x)=%d\n",t,x,y,dm);fflush(stdout);}
   if(y<x&&t>dm){printf("VIOLATION (%zu,%zu) color %d dm %d\n",x,y,t,dm);fflush(stdout);if(x>40)exit(0);}
   static int first[256];if(y<x&&!first[t]){first[t]=1;printf("  offdiag first %d at (%zu,%zu) dm %d\n",t,x,y,dm);}
   if(y==x&&t>dm){dm=t;printf("diag record %d at %zu\n",t,x);fflush(stdout);}
  } if(x%4000==3999){printf("done x=%zu\n",x);fflush(stdout);} }
 for(int i=0;i<40;i++)if(cnt[i])printf("%d:%ld ",i,cnt[i]);puts("");
 for(int i=0;i<12;i++){for(int j=0;j<12;j++)printf("%d ",T[i*N+j]);puts("");}
}
