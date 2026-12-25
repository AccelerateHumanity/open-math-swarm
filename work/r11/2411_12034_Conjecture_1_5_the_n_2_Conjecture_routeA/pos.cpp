// x fixed; e = permutation of P\x. final f(e). N_k = #{e: f(e)=e_k}. Test N_last<=N_k. Also pairwise star-disjointness.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int n; vector<U> dn;
static inline int fin(const int*e,int m){int a[16],l=0;for(int t=0;t<m;t++){int c=e[t];int i=l;for(;i>0;i--){if(dn[c]>>a[i-1]&1){int v=a[i-1];a[i]=c;c=v;}else a[i]=a[i-1];}a[0]=c;l++;}return a[0];}
int main(int c,char**v){n=atoi(v[1]);dn.resize(n);long tot=0,badk=0,badky=0,over=0,npair=0;double worst=0;
 function<void(int)> rec=[&](int i){
  if(i<n){for(U d=0;d<(1u<<i);d++){bool ok=1;for(int j=0;j<i&&ok;j++)if(d>>j&1&&(dn[j]&~d))ok=0;if(ok){dn[i]=d;rec(i+1);}}return;}
  for(int x=0;x<n;x++){vector<int>mn;for(int y=0;y<n;y++)if(!dn[y]&&(dn[x]>>y&1))mn.push_back(y);if(mn.size()<2)continue;tot++;
   vector<int>e;for(int i=0;i<n;i++)if(i!=x)e.push_back(i);e.push_back(x);
   vector<vector<long>>N(n,vector<long>(n-1));
   do{int f=fin(e.data(),n);for(int k=0;k<n-1;k++)if(e[k]==f)N[f][k]++;}while(next_permutation(e.begin(),e.end()-1));
   vector<long>S(n-1);bool by=0;for(int y=0;y<n;y++)for(int k=0;k<n-1;k++){S[k]+=N[y][k];if(N[y][k]<N[y][n-2])by=1;}
   bool b=0;for(int k=0;k<n-1;k++)if(S[k]<S[n-2])b=1;
   if(b&&badk++<3){printf("BADK x=%d dn:",x);for(U d:dn)printf(" %u",d);printf(" |");for(long s:S)printf(" %ld",s);puts("");}
   if(by&&badky++<3){printf("BADKY x=%d dn:",x);for(U d:dn)printf(" %u",d);puts("");for(int y:mn){for(long s:N[y])printf(" %ld",s);puts("");}}
   for(size_t p=0;p<mn.size();p++)for(size_t q=0;q<p;q++){int y=mn[p],w=mn[q];npair++;long o=0;
     vector<int>g;for(int i=0;i<n;i++)if(i!=x&&i!=w)g.push_back(i);g.push_back(x);vector<int>h(n);
     do{int f=fin(g.data(),n-1);if(!(dn[f]>>w&1))continue;h=g;for(int&t:h)if(t==y)t=w;int f2=fin(h.data(),n-1);if(dn[f2]>>y&1)o++;}while(next_permutation(g.begin(),g.end()-1));
     if(o&&over++<3){printf("OVER x=%d y=%d w=%d cnt %ld dn:",x,y,w,o);for(U d:dn)printf(" %u",d);puts("");}}
  }};
 rec(0);printf("n=%d tot=%ld badk=%ld badky=%ld pairs=%ld overlap=%ld\n",n,tot,badk,badky,npair,over);}
