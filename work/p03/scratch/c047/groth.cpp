// Conj 1.8 of 2605.10276: sum_{u<=v<=w} (-1)^{|w|-|v|} Upsilon_{perm(v)}(beta) coefficientwise >=0, all w in S_n, all u
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int fact[12];
int rk(const int*p,int n){int r=0;for(int i=0;i<n;i++){int c=0;for(int j=i+1;j<n;j++)c+=p[j]<p[i];r+=c*fact[n-1-i];}return r;}
void unrk(int r,int n,int*p){vector<int>a(n);iota(a.begin(),a.end(),0);for(int i=0;i<n;i++){int q=r/fact[n-1-i];r%=fact[n-1-i];p[i]=a[q];a.erase(a.begin()+q);}}
int main(int c,char**v){int N=atoi(v[1]);fact[0]=1;for(int i=1;i<12;i++)fact[i]=fact[i-1]*i;
 vector<vector<ll>>U(N+1);vector<int>D(N+1);
 for(int n=0;n<=N;n++){int d=n*(n-1)/2+1;D[n]=d;auto&A=U[n];A.assign((size_t)fact[n]*d,0);A[0]=1;
  // product over rows i=1..n-1 of (1+h_{n-1})...(1+h_i), acting on right (Demazure); beta^{crossings-length}
  for(int i=1;i<n;i++)for(int j=n-1;j>=i;j--){
   for(int r=0;r<fact[n];r++){int p[12];unrk(r,n,p);if(p[j-1]<p[j]){swap(p[j-1],p[j]);int s=rk(p,n);
     // new[s]=old[s]*(1+beta)+old[r]; new[r]=old[r]
     ll*a=&A[(size_t)r*d],*b=&A[(size_t)s*d];for(int k=d-1;k>=0;k--)b[k]=b[k]+(k?b[k-1]:0)+a[k];}}}
  ll mx=0;for(int r=0;r<fact[n];r++){ll s=0;for(int k=0;k<d;k++)s+=A[(size_t)r*d+k];if(s<0){puts("overflow");return 1;}mx=max(mx,s);}
  int d0=d;ll mb=0;for(int r=0;r<fact[n];r++)mb=max(mb,A[(size_t)r*d]);
  // test
  ll bad=0;vector<ll>F((size_t)(1<<n)*d);
  if(n>=2)for(int r=0;r<fact[n];r++){int p[12];unrk(r,n,p);
   for(int S=0;S<1<<n;S++){int q[12],m=0;for(int i=0;i<n;i++)if(S>>i&1)q[m++]=p[i];int t=rk(q,m);int sg=(n-m)&1?-1:1;ll*f=&F[(size_t)S*d];for(int k=0;k<d;k++)f[k]=k<D[m]?sg*U[m][(size_t)t*D[m]+k]:0;}
   for(int i=0;i<n;i++)for(int S=0;S<1<<n;S++)if(!(S>>i&1)){ll*f=&F[(size_t)S*d],*g=&F[(size_t)(S|1<<i)*d];for(int k=0;k<d;k++)f[k]+=g[k];}
   for(size_t z=0;z<F.size();z++)if(F[z]<0){if(bad++<3){printf("NEG n=%d w=",n);for(int i=0;i<n;i++)printf("%d",p[i]+1);printf(" U=%zu k=%zu val=%lld\n",z/d,z%d,F[z]);}}}
  printf("n=%d max Schubert %lld max sum %lld negatives %lld\n",n,mb,mx,bad);fflush(stdout);}
}
