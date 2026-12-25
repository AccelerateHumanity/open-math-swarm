// Exhaustive Moebius check. usage: mobius m maxN [seed-mod i n]
// forests: parent function via up-set sizes: S_{>=s}=[a_s,s]. lambda given by composition of m (multiplicities).
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef unsigned char u8;
int m; long maxN; long long posets=0,skipped=0,ivals=0,bad=0; int mx=0;
void run(const V&A,const V&mult){ // A[s]=a_s 0-indexed
  int g=mult.size(); V d; for(int c=0;c<g;c++)for(int j=0;j<mult[c];j++)d.push_back(c); // class 0 = largest value
  vector<V> P; V x(m); V rem=mult;
  function<bool(int)> rec=[&](int p){ if(p==m){P.push_back(x);return (long)P.size()<=maxN;}
    int lo=0; for(int q=A[p];q<p;q++)lo=max(lo,x[q]);
    for(int c=lo;c<g;c++)if(rem[c]){rem[c]--;x[p]=c;bool ok=rec(p+1);rem[c]++;if(!ok)return false;} return true;};
  if(!rec(0)){skipped++;return;}
  int N=P.size(),K=(m-1)*(g-1); if(N<=1){posets++;return;}
  auto inv=[&](const V&y){int r=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)r+=y[i]>y[j];return r;};
  sort(P.begin(),P.end(),[&](const V&a,const V&b){int i=inv(a),j=inv(b);return i!=j?i<j:a<b;});
  int KK=(K+31)/32*32; vector<u8> C((size_t)N*KK,0);
  for(int i=0;i<N;i++)for(int c=0;c<g-1;c++){int r=0;for(int k=0;k<m-1;k++){r+=P[i][k]<=c;C[(size_t)i*KK+c*(m-1)+k]=r;}}
  vector<signed char> Z((size_t)N*N,0);
  for(int i=0;i<N;i++)for(int j=i;j<N;j++){u8*a=&C[(size_t)i*KK],*b=&C[(size_t)j*KK];u8 t=0;for(int k=0;k<KK;k++)t|=(a[k]<b[k]);Z[(size_t)i*N+j]=t?0:-1;}
  // inversions of a multiset word are strictly monotone in Bruhat order => linear extension
  vector<short> f(N);
  for(int a=0;a<N;a++){ fill(f.begin()+a,f.end(),0); f[a]=1; 
    for(int z=a;z<N;z++){ if(!Z[(size_t)a*N+z])continue; int mu=f[z]; ivals++;
      if(abs(mu)>mx)mx=abs(mu);
      if(abs(mu)>1){bad++; if(bad<20){printf("BAD mu=%d upsets a=",mu);for(int q:A)printf("%d ",q+1);printf(" x=");for(int q:P[a])printf("%d",g-q);printf(" y=");for(int q:P[z])printf("%d",g-q);puts("");fflush(stdout);}}
      if(mu){short*F=&f[0];signed char*R=&Z[(size_t)z*N];short M=mu; for(int j=z+1;j<N;j++)F[j]+=M*R[j];}
    }}
  posets++;}
int main(int c,char**v){m=atoi(v[1]);maxN=atol(v[2]);int I=c>3?atoi(v[3]):0,n=c>4?atoi(v[4]):1;
  vector<V> F; V A(m); function<void(int)> rec=[&](int p){if(p==m){F.push_back(A);return;}
    int a=p; while(true){A[p]=a;rec(p+1); if(a==0)break; a=A[a-1];}}; rec(0);
  vector<V> L; for(int s=0;s<(1<<(m-1));s++){V x;int r=1;for(int i=0;i<m-1;i++)if(s>>i&1){x.push_back(r);r=1;}else r++;x.push_back(r);L.push_back(x);}
  long t=0; for(auto&f:F)for(auto&l:L)if(t++%n==I)run(f,l);
  printf("m=%d forests=%zu lambdas=%zu posets=%lld skipped=%lld intervals=%lld max|mu|=%d bad=%lld\n",m,F.size(),L.size(),posets,skipped,ivals,mx,bad);}
