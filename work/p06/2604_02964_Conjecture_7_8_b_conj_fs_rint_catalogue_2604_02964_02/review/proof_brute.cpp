// Independent check from the definitions, all of S_n for n<=10 (0-based).
// Boolean tested through Tenner's criterion (avoid 321 and 3412); w0(I) reverses the blocks of I.
// Compares |Lev_n|, sum rec(w), and per-w: rec(w) versus r(c,I).
#include <bits/stdc++.h>
using namespace std;
bool boolean_(const int*p,int n){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(p[j]<p[i])for(int k=j+1;k<n;k++)if(p[k]<p[j])return false;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(p[j]>p[i])for(int k=j+1;k<n;k++)if(p[k]<p[i])for(int l=k+1;l<n;l++)if(p[l]>p[k]&&p[l]<p[i])return false;
  return true;}
int main(){for(int n=1;n<=10;n++){vector<int>x(n);iota(x.begin(),x.end(),0);long cnt=0,R=0,r2=0,less=0,more=0;
  map<vector<int>,long> prof;
  do{ // x = w^{-1}
    int c[12],f[12],e[12];
    for(int i=0;i<n;){int j=i;while(j+1<n&&x[j]>x[j+1])j++;for(int t=i;t<=j;t++){c[t]=x[i+j-t];f[t]=i;e[t]=j;}i=j+1;}
    // c = w^{-1} w0(I) = (w0(I) w)^{-1}; inverse of Boolean is Boolean
    if(!boolean_(c,n))continue;
    cnt++;int w[12];for(int i=0;i<n;i++)w[x[i]]=i;
    int rec=0,m=-1;vector<int>chi(n);for(int j=0;j<n;j++){if(w[j]>m){rec++;m=w[j];}else chi[j]=1;}
    int r=0;for(int u=0;u<n;u++)if(f[u]==u){bool ok=true;for(int v=u+1;v<n;v++)if(c[v]<c[u])ok=false;r+=ok;}
    R+=rec;r2+=r;less+=rec<r;more+=rec>r;
    int F=n;while(F>1&&w[F-1]==F-1)F--;chi.push_back(F);if(n<=8)prof[chi]++;
  }while(next_permutation(x.begin(),x.end()));
  double E=0;for(auto&a:prof)for(auto&b:prof){int M=max(a.first[n],b.first[n]);int best=0,s=0;
     for(int i=n-1;i>=0;i--){s+=a.first[i]+b.first[i];if(i<=M)best=max(best,s+i);}best=max(best,M<=n?M:0);
     E+=double(best)*a.second*b.second;}
  printf("n=%d |Lev|=%ld rec=%ld r=%ld rec<r:%ld rec>r:%ld",n,cnt,R,r2,less,more);
  if(n<=8)printf(" E[FS]=%.6f",E/cnt/cnt);puts("");fflush(stdout);}}
