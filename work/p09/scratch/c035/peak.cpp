// B2 multiarrangement (a,b,c,d), |m|=2s: Delta=2 iff square system singular (mod prime test)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; const u P=2147483629ULL;
u pw(u a,u e){u r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
vector<vector<u>> B;
bool sing(int a,int b,int c,int d,int s){ // unknown f: y^0..y^{s-1-a}; g: y^b..y^{s-1}
  int n=c+d; vector<vector<u>> M(n,vector<u>(n));
  vector<pair<int,int>> col; for(int j=0;j<s-a;j++)col.push_back({0,j}); for(int j=b;j<s;j++)col.push_back({1,j});
  for(int k=0;k<n;k++){int j=col[k].second,g=col[k].first;
    for(int i=0;i<c;i++){u v=i<=j?B[j][i]:0; M[i][k]=g?(P-v)%P:v;}
    for(int i=0;i<d;i++){u v=i<=j?B[j][i]:0; M[c+i][k]=((j-i)&1)?(P-v)%P:v;}}
  for(int k=0;k<n;k++){int p=k;while(p<n&&!M[p][k])p++; if(p==n)return true; swap(M[p],M[k]); u inv=pw(M[k][k],P-2);
    for(int r=k+1;r<n;r++)if(M[r][k]){u q=P-M[r][k]*inv%P; for(int t=k+1;t<n;t++)M[r][t]=(M[r][t]+q*M[k][t])%P;}}
  return false;}
int main(int ac,char**av){int s0=atoi(av[1]),s1=atoi(av[2]),lo=atoi(av[3]),gap=atoi(av[4]),step=ac>5?atoi(av[5]):1;
 B.assign(s1+1,vector<u>(s1+1,0));for(int i=0;i<=s1;i++){B[i][0]=1;for(int j=1;j<=i;j++)B[i][j]=(B[i-1][j-1]+(j<=i-1?B[i-1][j]:0))%P;}
 long tot=0,hit=0;for(int s=s0;s<=s1;s+=step){long h=0,n=0;for(int a=lo;a<=s-lo;a++)for(int b=lo;b<=a-gap;b++)for(int c=lo;c<=s-lo;c++){int d=2*s-a-b-c;if(d<lo||d>c-gap)continue; if(c+d>s)continue; n++; if(sing(a,b,c,d,s)){h++; if(h<=6)printf("s=%d (%d,%d,%d,%d)\n",s,a,b,c,d);}}
  tot+=n;hit+=h; if(h||s%10==0)printf("s=%d n=%ld hits=%ld\n",s,n,h),fflush(stdout);} printf("total %ld hits %ld\n",tot,hit);}
