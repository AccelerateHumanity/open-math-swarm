// Independent check, no Vieta tree. For a>=b>=c>=1, S=3+l1+l2+l3, put
// f(t)=t^2-(S b c-l3 b-l2 c)t+(b^2+c^2+l1 b c). Then f(b)<=0, so a is the LARGER root of f,
// hence a>=(S b c-l3 b-l2 c)/2, which bounds (b,c) given a<=N. All ordered solutions are found.
#include <bits/stdc++.h>
using namespace std; typedef long long L;
int main(int n,char**v){L N=atoll(v[1]);int K=atoi(v[2]);long total=0,bad=0;
for(L l1=0;l1<=K;l1++)for(L l2=0;l2<=K;l2++)for(L l3=0;l3<=K;l3++){
 L S=3+l1+l2+l3;map<L,vector<pair<L,L>>>m;
 for(L c=1;c<=N;c++){ if(S*c*c-l3*c-l2*c>2*N)break;
  for(L b=c;b<=N;b++){L s=S*b*c-l3*b-l2*c;if(s>2*N)break;
   L D=s*s-4*(b*b+c*c+l1*b*c);if(D<0)continue;L r=sqrtl((long double)D);while(r*r>D)r--;while((r+1)*(r+1)<=D)r++;
   if(r*r!=D||(s+r)%2)continue;L a=(s+r)/2;if(a<b||a>N)continue;
   if(a*a+b*b+c*c+l3*a*b+l1*b*c+l2*c*a!=S*a*b*c)abort();
   m[a].push_back({b,c});total++;}}
 for(auto&p:m)if(p.second.size()>1){bad++;printf("lambda=(%lld,%lld,%lld) a=%lld:",l1,l2,l3,p.first);for(auto&q:p.second)printf(" (%lld,%lld)",q.first,q.second);puts("");}}
printf("ordered solutions %ld, collisions %ld\n",total,bad);}
