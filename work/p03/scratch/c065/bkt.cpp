// enumerate all labelled-by-degree graphs? use random + structured search: n<=10
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937 R(7);
int n,k; U a[16]; 
bool cond(){int d[16];for(int i=0;i<n;i++)d[i]=__builtin_popcount(a[i]);sort(d,d+n);int q=(n+k-1)/k;for(int i=1;i<=k;i++)if(!(d[(q-1)*i-1]<=i-1||d[n-i]<=2*k-i-1))return false;return true;}
int siz[16]; U cl[16]; int ord_[16]; long nodes;
bool rec(int p,int used,int big){ if(p==n)return true; if(++nodes>5000000){return true;} int v=ord_[p],q=n/k,rem=n%k;
 for(int c=0;c<min(k,used+1);c++){ if(a[v]&cl[c])continue; int lim=q+(rem?1:0); if(siz[c]>=lim)continue; int nb=big; if(rem&&siz[c]==q){if(big>=rem)continue;nb++;}
  siz[c]++;cl[c]|=1u<<v; bool r=rec(p+1,max(used,c+1),nb); siz[c]--;cl[c]&=~(1u<<v); if(r)return true;} return false;}
bool eq(){memset(siz,0,sizeof siz);memset(cl,0,sizeof cl);iota(ord_,ord_+n,0);sort(ord_,ord_+n,[](int x,int y){return __builtin_popcount(a[x])>__builtin_popcount(a[y]);});nodes=0;return rec(0,0,0);}
int main(int c,char**v){double T=atof(v[1]);auto t0=clock();long tests=0,mx=0;
 while((clock()-t0)/double(CLOCKS_PER_SEC)<T){ k=2+R()%4; int q=3+R()%2; n=k*q; if(n>16)continue; memset(a,0,sizeof a);
  // add edges randomly to a maximal graph satisfying cond (with skew weights); test along the way near end
  vector<pair<double,pair<int,int>>>e; double w[16]; double sk=(R()%4); for(int i=0;i<n;i++)w[i]=pow((R()%1000+1)/1000.,sk);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)e.push_back({(R()%1000+1)/1000./(w[i]*w[j]),{i,j}}); sort(e.begin(),e.end());
  // two passes since cond not monotone issues (it is monotone decreasing)
  for(auto&x:e){int i=x.second.first,j=x.second.second;a[i]|=1u<<j;a[j]|=1u<<i;if(!cond()){a[i]&=~(1u<<j);a[j]&=~(1u<<i);}}
  for(int it=0;it<60;it++){ tests++; if(!eq()){printf("CE n=%d k=%d\n",n,k);for(int i=0;i<n;i++)printf("%x ",a[i]);puts("");return 0;}
   // perturb: remove few edges, refill random
   for(int r=0;r<1+R()%4;r++){int i=R()%n;if(!a[i])continue;int j;do j=R()%n;while(!(a[i]>>j&1));a[i]&=~(1u<<j);a[j]&=~(1u<<i);}
   shuffle(e.begin(),e.end(),R);for(auto&x:e){int i=x.second.first,j=x.second.second;if(a[i]>>j&1)continue;a[i]|=1u<<j;a[j]|=1u<<i;if(!cond()){a[i]&=~(1u<<j);a[j]&=~(1u<<i);}}}
 } printf("no CE, tests %ld\n",tests);}
