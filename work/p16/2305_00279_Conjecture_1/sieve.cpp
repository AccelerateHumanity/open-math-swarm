// Exact sieve. stdin: graph6 (n<=11) connected graphs. Prints G if the complement is connected and
// prod_{k=1}^{n-1}(L-k) kills e_i-e_{i+1} for all i (necessary and sufficient for integral Laplacian then).
#include <cstdio>
#include <cstring>
#include <cstdint>
typedef int64_t I;
int main(){char s[64];long tot=0,co=0,out=0;while(fgets(s,64,stdin)){int n=s[0]-63;unsigned a[12]={0};int b=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if(((s[1+b/6]-63)>>(5-b%6))&1){a[i]|=1u<<j;a[j]|=1u<<i;}
 tot++;unsigned all=(1u<<n)-1,R=1,F=1;while(F){int v=__builtin_ctz(F);F&=F-1;unsigned N=all&~a[v]&~(1u<<v)&~R;R|=N;F|=N;}
 if(R!=all)continue;co++;bool ok=true;
 for(int st=0;st+1<n&&ok;st++){I x[12]={0},y[12];x[st]=1;x[st+1]=-1;
  for(int k=1;k<n;k++){for(int i=0;i<n;i++){I t=(I)(__builtin_popcount(a[i])-k)*x[i];for(unsigned m=a[i];m;m&=m-1)t-=x[__builtin_ctz(m)];y[i]=t;}memcpy(x,y,sizeof(I)*n);}
  for(int i=0;i<n;i++)if(x[i])ok=false;}
 if(ok){out++;fputs(s,stdout);}}
 printf("#read %ld coconnected %ld survivors %ld\n",tot,co,out);}
