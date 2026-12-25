#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){ double b=atof(argv[1]); int N=atoi(argv[2]); vector<long double> a(N+1,0);
 // sum_k a_k G(n,k) = n^-b ; G=1/2(1+gcd/n)
 // maintain prefix S=sum a_k ; need sum a_k gcd(n,k) = sum_{d|n} phi(d) A_d(n/d): compute directly via divisor sections
 vector<int> phi(N+1); for(int i=0;i<=N;i++)phi[i]=i; for(int p=2;p<=N;p++) if(phi[p]==p) for(int j=p;j<=N;j+=p) phi[j]-=phi[j]/p;
 vector<long double> Ad(N+1,0); // Ad[d] = sum_{l: dl < n} a_{dl}, updated as we go
 vector<vector<int>> divs(N+1); for(int d=1;d<=N;d++) for(int j=d;j<=N;j+=d) divs[j].push_back(d);
 long double A=0; long double maxna=0; int maxat=0;
 for(int n=1;n<=N;n++){ // equation: 1/2 (A_{n-1} + a_n) + 1/(2n) (sum_{d|n} phi(d) Ad[d] + n a_n) = n^-b, where Ad excludes a_n
   long double s=0; for(int d:divs[n]) s+=phi[d]*Ad[d];
   long double rhs=powl(n,-b); // a_n*(1/2+1/2) = rhs - A/2 - s/(2n)
   long double an = rhs - A/2 - s/(2*n); a[n]=an; A+=an; for(int d:divs[n]) Ad[d]+=an;
   if(n>=100 && fabsl(an)*n>maxna){maxna=fabsl(an)*n;maxat=n;}
   if((n & (n-1))==0 || n==N) printf("n=%d  A n^b/2=%.6Lf  nA=%.5Lf  a_n*n=%.5Lf  A2=%.4Lf A3=%.4Lf\n",n,A*powl(n,b)/2,A*n,an*n,Ad[2],Ad[3]);
 }
 printf("max |a_n| n for n>=100: %.4Lf at %d\n",maxna,maxat);
}
