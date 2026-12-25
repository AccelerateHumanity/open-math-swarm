// Convex chains (0,0)->(n,n): multisets of primitive vectors in the closed quadrant with sum (n,n).
// Predicted log ~ 3 (zeta(3)/zeta(2))^{1/3} n^{2/3}; checks the exponent of one cone (Lemmas 3,4) with T=n^2/2.
#include <bits/stdc++.h>
using namespace std; int main(){int n=800;int S=n+1;vector<double>f(S*S,0);double sc=1;f[0]=1;
 vector<int> t={50,100,200,400,800};
 // scale by tilting: weight e^{-l(x+y)} keeps numbers in range
 double C=1.2020569031595942/(M_PI*M_PI/6); double l=cbrt(C/n);
 for(int a=0;a<=n;a++)for(int b=0;b<=n;b++)if(std::gcd(a,b)==1){double w=exp(-l*(a+b));
  for(int x=a;x<=n;x++){double*p=&f[x*S],*q=&f[(x-a)*S];for(int y=b;y<=n;y++)p[y]+=w*q[y-b];}}
 double prev=0,pn=0;for(int m:t){double L=log(f[m*S+m])+l*2*m;double u=pow(m,2./3);
  // log count = c u - (some) log m + const ; report raw ratio and slope corrected
  printf("n=%d log=%.4f ratio=%.4f slope=%.4f\n",m,L,L/u,pn?(L-prev)/(u-pn):0.);prev=L;pn=u;}
 printf("predicted %.4f\n",3*cbrt(C));}
