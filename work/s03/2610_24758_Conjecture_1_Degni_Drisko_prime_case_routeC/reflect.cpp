// Independent numerical test (from the definitions) for arXiv:2610.24758, Conjecture 1.
// M=2^p-1; leader: odd s>=1 with s <= min(x, M-x) for all x = 2^i s mod M.
// Tests for consecutive leaders s<t: (R) s+t=2m, m the point of (s,t) with largest power of 2;
// (B) s xor (t-1) is a block of low ones. Also the count 2*#leaders = (2^p-2)/p.
// With "direct" (p<=23): brute-force first occurrences by rank, compare with {2s-1,2s}, and test adjacency.
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std; typedef uint64_t u;
u rk(u x){for(int s=1;s<64;s*=2)x^=x>>s;return x;}
int main(){ for(int p:{3,5,7,11,13,17,19,23,29,31}){
 u M=(1ull<<p)-1,prev=0,cnt=0,badR=0,badB=0; vector<u> L;
 for(u s=1;3*s<M+1;s+=2){u x=s;bool ok=true;
  for(int i=1;i<p&&ok;i++){x*=2;if(x>M)x-=M; if(x<s||M-x<s)ok=false;}
  if(!ok)continue; cnt++; if(p<=23)L.push_back(s);
  if(prev){u a=prev,b=s; u hi=63-__builtin_clzll(a^b); u m=(b>>hi)<<hi; 
   // m lies in (a,b] ; b odd, so m=b only if hi=0, impossible (a,b odd)
   if(a+b!=2*m)badR++; u d=a^(b-1); if(d==0||(d&(d+1)))badB++;}
  prev=s;}
 printf("p=%d leaders=%llu count_ok=%d badR=%llu badB=%llu",p,(unsigned long long)cnt,2*cnt==(M-1)/p,(unsigned long long)badR,(unsigned long long)badB);
 if(p<=23){size_t k=0;bool same=true;u pw=0,badA=0;
  for(u r=1;r<=M;r++){u w=r^(r>>1);if(w==M)continue;bool f=true,adj=false;u y=w;
   for(int i=0;i<p;i++){if(rk(y)<r){f=false;break;} if(pw&&__builtin_popcountll(y^pw)==1)adj=true; y=((y<<1)|(y>>(p-1)))&M;}
   if(!f)continue; if(k>=2*L.size()||r!=2*L[k/2]-1+k%2)same=false; if(pw&&!adj)badA++; k++;pw=w;}
  printf(" direct: same_as_leaders=%d nonadjacent=%llu",same&&k==2*L.size(),(unsigned long long)badA);}
 puts("");fflush(stdout);} }
