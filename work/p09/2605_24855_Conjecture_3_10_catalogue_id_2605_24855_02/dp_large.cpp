// Exact DP, one n at a time. W(T)=sum_e s(n-s). good = no branch >n/2 at the centre(s); bad = such a branch (centre, median disjoint).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll NEG=-1e15;
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]),st=atoi(v[3]);
for(int n=a;n<=b;n+=st){int H=n/2;vector<ll> le(n+1,NEG),ex(n+1,NEG);ex[1]=0;ll mg=1e15;int md=0;
 for(int h=0;h<=H;h++){ // ex: best rooted tree exact height h by size; le: height<h
  static ll K[3][2][8000];for(auto&x:K)for(auto&y:x)fill(y,y+n+1,NEG);K[0][0][0]=0;
  for(int s=1;s<n;s++){ll g=(ll)s*(n-s),e=ex[s]<0?NEG:ex[s]+g,l=le[s]<0?NEG:le[s]+g;int B=2*s>n;
   if(e<0&&l<0)continue;
   ll m2=max(e,l);
   for(int m=s;m<n;m++){for(int z=0;z<2;z++){int nz=z|B;
     ll c0=K[0][z][m-s],c1=K[1][z][m-s],c2=K[2][z][m-s];
     if(l>=0){K[0][nz][m]=max(K[0][nz][m],c0+l);K[1][nz][m]=max(K[1][nz][m],c1+l);}
     K[2][nz][m]=max(K[2][nz][m],c2+m2);
     if(e>=0){K[1][nz][m]=max(K[1][nz][m],c0+e);K[2][nz][m]=max(K[2][nz][m],c1+e);}}}}
  auto rep=[&](int d,ll g,ll b){if(c>4)printf("max %d %d %lld %lld\n",n,d,max(g,b),max(b,-1LL));if(b<0)return;if(g<0){printf("BAD n=%d d=%d only heavy trees\n",n,d);return;}if(b>=g)printf("%s n=%d d=%d heavy %lld other %lld\n",b>g?"BAD":"TIE",n,d,b,g);if(g-b<mg)mg=g-b,md=d;};
  if(2*h+2<n)rep(2*h+2,K[2][0][n-1],K[2][1][n-1]);
  if(2*h+3<n){ll g=NEG,b=NEG;for(int x=1;x<n;x++){int o=n-x;ll A[2],O[2];for(int z=0;z<2;z++)A[z]=max(K[1][z][x-1],K[2][z][x-1]),O[z]=max(K[1][z][o-1],K[2][z][o-1]);
   ll e=(ll)x*o;if(A[0]>=0&&O[0]>=0)g=max(g,A[0]+O[0]+e);if(A[1]>=0&&O[0]>=0)b=max(b,A[1]+O[0]+e);}rep(2*h+3,g,b);}
  for(int s=1;s<=n;s++)le[s]=max(le[s],ex[s]);
  ex[1]=NEG;for(int s=2;s<=n;s++)ex[s]=max({K[1][0][s-1],K[1][1][s-1],K[2][0][s-1],K[2][1][s-1],NEG});
 }
 printf("n=%d min gap %lld at d=%d\n",n,mg,md);fflush(stdout);}}
