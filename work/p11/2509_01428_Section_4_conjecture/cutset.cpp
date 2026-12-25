// random odd H, all labels l: deficiency n-|S| of largest l-cut set S (l|_S in image of Laplacian of H[S] mod 2)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; int n; u A[24];
bool ok(u S,u l){ // solve Lx=l on S
 vector<u> rows; for(int i=0;i<n;i++)if(S>>i&1){u r=A[i]&S; if(__builtin_popcount(r)&1)r|=1u<<i; if(l>>i&1)r|=1u<<n; rows.push_back(r);}
 u b[25]={0}; for(u r:rows){ while(r){int k=__builtin_ctz(r); if(k==n)return false; if(b[k])r^=b[k]; else{b[k]=r;break;}} } return true;}
int main(int a,char**v){ n=atoi(v[1]); double T=atof(v[2]); mt19937 r(atoi(v[3])); auto t0=time(0); map<int,long> hist; int worst=0;long g=0;
 while(time(0)-t0<T){ double pr=(r()%9+1)/10.0; for(int i=0;i<n;i++)A[i]=0; auto tog=[&](int i,int j){A[i]^=1u<<j;A[j]^=1u<<i;};
  int cls=1+r()%n; vector<int>c(n);for(auto&x:c)x=r()%cls; vector<int>M(cls*cls);for(auto&x:M)x=r()/4294967296.0<pr;
  bool st=r()%2; for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(st?M[min(c[i],c[j])*cls+max(c[i],c[j])]:(r()/4294967296.0<pr))tog(i,j);
  vector<int> e; for(int i=0;i<n;i++)if(!(__builtin_popcount(A[i])&1))e.push_back(i); shuffle(e.begin(),e.end(),r); for(size_t i=0;i+1<e.size();i+=2)tog(e[i],e[i+1]); g++;
  u F=(1u<<n)-1; for(int q=0;q<200;q++){u l=r()&F; int d=n; if(ok(F,l))d=0; else for(int i=0;i<n&&d==n;i++)if(ok(F^(1u<<i),l))d=1; if(d==n){for(u S=0;S<=F;S++){int k=n-__builtin_popcount(S); if(k<d&&ok(S,l))d=k;}}
   hist[d]++; if(d>worst){worst=d;printf("deficiency %d l=%u A:",d,l);for(int i=0;i<n;i++)printf(" %u",A[i]);puts("");}}}
 printf("n=%d graphs=%ld deficiency hist:",n,g);for(auto&p:hist)printf(" %d:%ld",p.first,p.second);puts("");}
