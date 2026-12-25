// exact counts: m=4 by DP on the 6 margins; usage: exact NMAX
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef long double ld;
int main(int c,char**v){int M=atoi(v[1]);const int B=M+1;int id[4][4],q=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)id[i][j]=q++;
 long pw[6];pw[0]=1;for(int i=1;i<6;i++)pw[i]=pw[i-1]*B;long Z=pw[5]*B;vector<double>a(Z,0),b;a[0]=1; // coordinate=#voters i over j
 int p[4]={0,1,2,3};vector<long>st;do{long o=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(p[i]<p[j])o+=pw[id[i][j]];st.push_back(o);}while(next_permutation(p,p+4));
 double prev=0;for(int n=1;n<=M;n++){b.assign(Z,0);for(long x=0;x<Z;x++)if(a[x]!=0)for(long o:st)b[x+o]+=a[x]/24;a.swap(b);
  if(n%2==0){ld s=0;for(long x=0;x<Z;x++)if(a[x]!=0){int d[6];long y=x;for(int i=0;i<6;i++){d[i]=y%B;y/=B;}bool w=false;
    for(int i=0;i<4&&!w;i++){bool ok=true;for(int j=0;j<4;j++)if(j!=i){int k=i<j?d[id[i][j]]:n-d[id[j][i]];if(2*k<n)ok=false;}w=ok;}if(w)s+=a[x];}
   printf("m=4 n=%d C=%.12Lf diff_prev=%.12Lf\n",n,s,(ld)prev-s);fflush(stdout);prev=s;}}}
