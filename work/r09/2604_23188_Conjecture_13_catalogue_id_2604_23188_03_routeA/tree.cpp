// Enumerate every binary word (first letter a, WLOG by complement) with at most s distinct abelian squares.
// A violation of the intended Conjecture 13 needs sq <= F(A,B)-1, and F(A,B) <= (n+4)/4,
// so the finished tree for s settles every word of length n <= 4s+3.
// usage: tree s part parts      (parts split by the prefix of length 12)
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using namespace std;
const int N=512; int s,part,parts; int pre[N]; unsigned char w[N]; int16_t lcs[N][N];
long long nodes=0,viol=0,lastid=0; int maxlen=0; long long bylen[N]; long long tight[40]; int maxruns[8];
static inline int F(int A,int B){return (A+2)/4+(B+2)/4;}
void rec(int L,int sq,int runs){
  if(L==12){ if((lastid++)%parts!=part) return; }
  if(L>=12||part==0){ nodes++; bylen[L]++; if(L>maxlen)maxlen=L;
    int B=pre[L],A=L-B;
    if(A>=4&&B>=4){int d=sq-F(A,B); if(d<0){viol++; printf("VIOL "); for(int i=1;i<=L;i++)putchar('a'+w[i]);printf(" %d\n",sq);}
      else if(d<8&&L>=40){ if(runs>maxruns[d])maxruns[d]=runs; } } }
  if(L+1>=N){printf("too long\n");exit(1);}
  for(int c=0;c<2;c++){ if(L==0&&c)continue; int M=L+1; w[M]=c; pre[M]=pre[L]+c;
    int16_t*o=lcs[L],*q=lcs[M]; int16_t r=0; q[0]=0;
    for(int j=1;j<=L;j++){ int16_t v=(w[j]==c)?(int16_t)(o[j-1]+1):(int16_t)0; q[j]=v; r=max(r,v);} q[M]=0; 
    int t=sq; int P=pre[M];
    for(int m=r/2+1;2*m<=M;m++) t+=(P-2*pre[M-m]+pre[M-2*m]==0);
    if(t<=s) rec(M,t,runs+(L==0||w[L]!=c)); }
}
int main(int c,char**v){ s=atoi(v[1]);part=atoi(v[2]);parts=atoi(v[3]); rec(0,0,0);
 printf("s=%d part %d/%d nodes=%lld maxlen=%d viol=%lld runs(excess0..7,n>=40):",s,part,parts,nodes,maxlen,viol); for(int i=0;i<8;i++)printf(" %d",maxruns[i]); puts("");}
