// Conjecture N test: T strong order n, q = #noncritical. Is s_{n-h} >= C(q,h) for 2h<=q ?  (and for all h<=n-3?)
// Also hereditary lemma H: #{w ncr : ncr(T-w) >= q-1} >= q ?
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; typedef long long ll;
int main(int argc,char**argv){int n=atoi(argv[1]);U F=(1u<<n)-1;string line;
 vector<U> bysize;for(int k=3;k<=n;k++)for(U S=0;S<=F;S++)if(__builtin_popcount(S)==k)bysize.push_back(S);
 vector<char> st(F+1,0);ll C[20][20]={{0}};for(int i=0;i<20;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 ll tot=0,vN=0,vNall=0,vH=0;
 while(getline(cin,line)){if(line.size()<(size_t)n*(n-1)/2)continue;U o[20]={0};int p=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(line[p++]=='1')o[i]|=1u<<j;else o[j]|=1u<<i;}
  tot++;int s[20]={0};
  for(U S:bysize){int k=__builtin_popcount(S);char r=0;
   if(k==3){r=1;for(U a=S;a;a&=a-1)if(__builtin_popcount(o[__builtin_ctz(a)]&S)!=1)r=0;}
   else for(U a=S;a;a&=a-1){int w=__builtin_ctz(a);U T=S&~(1u<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}
   st[S]=r;if(r)s[k]++;}
  int q=0;for(int w=0;w<n;w++)q+=st[F&~(1u<<w)];
  for(int h=1;h<=n-3;h++)if(q>=n-2&&s[n-h]<C[n-2][h]){if(2*h<=q){vN++;if(vN<4)printf("N-viol q=%d h=%d s=%d %s\n",q,h,s[n-h],line.c_str());}else vNall++;}
  if(n>=5){int good=0;for(int w=0;w<n;w++){U R=F&~(1u<<w);if(!st[R])continue;int qq=0;for(int u=0;u<n;u++)if(u!=w)qq+=st[R&~(1u<<u)];if(qq>=q-1)good++;}if(good<q)vH++;}
 }
 printf("n=%d T=%lld  N-violations(2h<=q)=%lld  (2h>q)=%lld  H-violations=%lld\n",n,tot,vN,vNall,vH);}
