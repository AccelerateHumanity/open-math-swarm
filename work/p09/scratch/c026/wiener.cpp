// 2605.24855 Conj 3.10: exact DP; W(T)=sum_edges s(n-s). best with centre in median vs best with a branch >n/2 hanging from the centre
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll NEG=-1e15;
int main(int c,char**v){int N=atoi(v[1]);int bad=0,ties=0;
for(int n=4;n<=N;n++){int H=n/2+1;
 // K[h][q][m][big]: forest of trees height<=h, total m, q=min(2,#exact height h), big=1 if some tree >n/2
 vector<vector<ll>> Gle(H+1,vector<ll>(n+1,NEG)),Gex=Gle;
 for(int h=0;h<=H;h++){
  if(h==0){Gle[0][1]=Gex[0][1]=0;}
  // forest over children of height<=h
  static ll K[3][2][400];for(auto&a:K)for(auto&b:a)for(ll&x:b)x=NEG;K[0][0][0]=0;
  auto lower=[&](int s){return h?Gle[h-1][s]:NEG;};
  for(int s=1;s<=n-1;s++){ll e=Gex[h][s]+(ll)s*(n-s),l=lower(s)+(ll)s*(n-s);int B=2*s>n;
   if(e<0&&l<0)continue;
   for(int m=s;m<=n-1;m++)for(int q=0;q<3;q++)for(int b=0;b<2;b++){ll cur=K[q][b][m-s];if(cur<0)continue;int nb=b|B;
     if(l>=0)K[q][nb][m]=max(K[q][nb][m],cur+l); if(e>=0){int nq=min(2,q+1);K[nq][nb][m]=max(K[nq][nb][m],cur+e);}}}
  // even diameter 2(h+1)
  {ll g=K[2][0][n-1],b=K[2][1][n-1];if(b>=0){if(b>g){bad++;printf("BAD even n=%d d=%d %lld>%lld\n",n,2*(h+1),b,g);}else if(b==g)ties++,printf("tie n=%d d=%d\n",n,2*h+2);}}
  // odd diameter 2h+3: two centres each a tree with exact height h+1
  {ll g=NEG,b=NEG;for(int a=1;a<n;a++){int o=n-a;ll A[2],O[2];for(int z=0;z<2;z++)A[z]=max(K[1][z][a-1],K[2][z][a-1]),O[z]=max(K[1][z][o-1],K[2][z][o-1]);
    ll e=(ll)a*(n-a);if(A[0]>=0&&O[0]>=0)g=max(g,A[0]+O[0]+e);if(A[1]>=0&&O[0]>=0)b=max(b,A[1]+O[0]+e);}
   if(b>=0){if(b>g){bad++;printf("BAD odd n=%d d=%d %lld>%lld\n",n,2*h+3,b,g);}else if(b==g)ties++,printf("tie n=%d d=%d\n",n,2*h+3);}}
  if(h<H)for(int s=2;s<=n;s++){ll ex=max({K[1][0][s-1],K[1][1][s-1],K[2][0][s-1],K[2][1][s-1]});Gex[h+1][s]=ex;}
  if(h>0)for(int s=1;s<=n;s++)Gle[h][s]=max(Gle[h-1][s],Gex[h][s]);
 }}
printf("done bad %d ties %d\n",bad,ties);}
