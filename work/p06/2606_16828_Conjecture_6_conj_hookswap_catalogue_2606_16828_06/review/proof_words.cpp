// Independent check via boundary words. A nonempty partition is a 0/1 word E..N (E=0 column step, N=1 row step),
// read from bottom left; it starts with E and ends with N; its length is lambda_1+length(lambda).
// A move deletes one letter, then leading N's and trailing E's are trimmed.
// Tests, for all partitions with lambda_1+length <= M: the theorem, (T), both outcome criteria, (G), (F1), (F2).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std; typedef uint32_t u;
int main(int c,char**v){int M=atoi(v[1]); vector<vector<uint8_t>> g(M+1),h(M+1);
 // word of length m stored as m-bit integer, first letter = top bit
 g[0]={0};h[0]={1};
 long tot=0,ev=0,hooks=0,nG=0,n1=0,n2=0,bad=0;
 for(int m=2;m<=M;m++){ g[m].assign(1u<<(m-1),0); h[m].assign(1u<<(m-1),0); // top bit is 0
  for(u w=1;w<(1u<<(m-1));w+=2){ uint64_t s0=0,s1=0;
   for(int i=0;i<m;i++){ u x=((w>>(i+1))<<i)|(w&((1u<<i)-1)); int l=m-1;
     while(l&&((x>>(l-1))&1)){l--;x&=(1u<<l)-1;}
     while(l&&!(x&1)){x>>=1;l--;}
     s0|=1ull<<g[l][x]; s1|=1ull<<h[l][x]; }
   int G=__builtin_ctzll(~s0),H=__builtin_ctzll(~s1); g[m][w]=G;h[m][w]=H; tot++;
   // run pairs, largest part first = from the low end: N-run then E-run
   int a[32],b[32],k=0; for(int i=0;i<m;){int p=0,q=0; while(i<m&&((w>>i)&1)){p++;i++;} while(i<m&&!((w>>i)&1)){q++;i++;} a[k]=p;b[k++]=q;}
   auto A=[&](int i){return a[i]==1&&b[i]%2;}; auto B=[&](int i){return b[i]==1&&a[i]%2;};
   int L=0,R=0; while(L<k&&A(L))L++; while(R<k&&B(k-1-R))R++;
   int D=L+R<k?L+R:k; bool cov=L+R>=k, V=H==1, hk=k==2&&A(0)&&B(1); hooks+=hk;
   // hook directly from the word: E N^(r-1) E^(c-1) N, r,c even
   bool hk2=false; for(int r=2;r<m;r+=2){int cc=m-r; if(cc<2||cc%2)continue; u z=(((1u<<(r-1))-1)<<cc)|1; if(z==w)hk2=true;}
   bad+= hk!=hk2; bad+= (G==0&&V)!=hk2;
   bad+= (G==0)!=(m%2==0&&D%2==0); bad+= (H==0)!=(m%2==0&&(cov?k%2==1:D%2==0));
   if(m%2==0){ev++; bad+= V!=hk2;}
   else { if(cov)bad++; if(k-L-R>1||(a[L]>=2&&b[L]>=2)){nG++; bad+= V!=((L+R)%2==0);}
    if(k>=2&&a[0]==1&&b[0]%2==0&&a[1]==1&&b[1]==1&&R==k-1){n1++;int n=k-2;bad+= V!=(n>=2&&n%2==0);}
    if(a[0]==2&&b[0]==1&&R==k-1){n2++;int n=k-1;bad+= V!=(n>=2&&n%2==0);} }
  }}
 printf("nonempty partitions with lambda_1+length<=%d: %ld (even %ld, even-by-even hooks %ld); G %ld F1 %ld F2 %ld; failures %ld\n",M,tot,ev,hooks,nG,n1,n2,bad);}
