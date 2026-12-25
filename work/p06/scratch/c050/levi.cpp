// count of Lev_n and total number of records, via Boolean c=b^{-1} and interval partitions
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int n; ll T0,T1;
// Boolean perms in S_n: products over the first/last insertion: generate w in S_{k+1} from w' in S_k (w'.1): w'·1, w'·s_k·(right), s_k·w' , distinct when... use set per level
int main(){ vector<vector<signed char>> L={{0}};
 for(n=1;n<=18;n++){ T0=T1=0;
  for(auto&c:L){ // DP
   static ll A[20][20],B[20][20]; int mn[21];mn[n]=99;for(int i=n-1;i>=0;i--)mn[i]=min(mn[i+1],(int)c[i]);
   ll t0=0,t1=0;
   for(int s=n-1;s>=0;s--)for(int e=s;e<n;e++){A[s][e]=B[s][e]=0;if(e>s&&c[e]<c[e-1]){for(int f=e;f<n;f++)A[s][f]=B[s][f]=0;break;}
     ll a=0,b=0;if(e==n-1)a=1;else for(int f=e+1;f<n;f++)if(c[s]<c[f]){a+=A[e+1][f];b+=B[e+1][f];}
     if(c[s]<mn[e+1])b+=a;A[s][e]=a;B[s][e]=b;}
   for(int e=0;e<n;e++){t0+=A[0][e];t1+=B[0][e];}T0+=t0;T1+=t1;}
  printf("%d %zu %lld %lld\n",n,L.size(),T0,T1);fflush(stdout);
  // extend: w.1, w*s_n (swap last two positions), s_n*w (swap values n-1,n); equal iff w fixes last
  vector<vector<signed char>> K;K.reserve(L.size()*27/10);for(auto&c:L){auto z=c;z.push_back(n);K.push_back(z);auto a=z;swap(a[n-1],a[n]);K.push_back(a);if(c[n-1]!=n-1){for(auto&x:z)x=x==n?n-1:x==n-1?n:x;K.push_back(z);}}
  L.swap(K);} }
