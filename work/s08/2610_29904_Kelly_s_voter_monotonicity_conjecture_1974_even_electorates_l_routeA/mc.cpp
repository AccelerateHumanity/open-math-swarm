// paired Monte Carlo: C(m,n)-C(m,n+2) estimated on common profiles; usage mc m trials nmax seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std; static uint64_t s[2];
static inline uint64_t rn(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
int main(int c,char**v){int m=atoi(v[1]);long R=atol(v[2]);int M=atoi(v[3]);s[0]=atoi(v[4])*7919ULL+12345;s[1]=88172645463325252ULL;for(int i=0;i<50;i++)rn();
 vector<int>p(m);vector<int>S(m*m);vector<long>cnt(M+2),up(M+2),dn(M+2);
 for(long r=0;r<R;r++){fill(S.begin(),S.end(),0);int last=1;
  for(int n=1;n<=M;n++){for(int i=0;i<m;i++)p[i]=i;for(int i=m-1;i>0;i--)swap(p[i],p[(unsigned __int128)rn()*(i+1)>>64]);
   for(int i=0;i<m;i++)for(int j=0;j<m;j++)S[i*m+j]+=(p[i]>p[j])-(p[i]<p[j]);
   if(n%2==0){int w=0;for(int i=0;i<m&&!w;i++){int ok=1;for(int j=0;j<m;j++)if(S[i*m+j]<0){ok=0;break;}w=ok;}
    cnt[n]+=w; if(n>2){up[n-2]+=last&&!w;dn[n-2]+=!last&&w;} last=w;}}}
 for(int n=2;n+2<=M;n+=2){double d=double(up[n]-dn[n])/R,se=sqrt(double(up[n]+dn[n]))/R;printf("m=%d n=%d C=%.5f diff=%.6f se=%.6f z=%.1f\n",m,n,double(cnt[n])/R,d,se,se>0?d/se:0);}}
