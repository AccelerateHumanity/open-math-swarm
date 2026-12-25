// Spider S(a,b,C,1): is type lambda (distinct sizes+mults) realizable? sieve by families.
#include <bits/stdc++.h>
using namespace std;
typedef vector<pair<int,int>> L; // (size,mult)
typedef bitset<2048> B;
static bool window(const L&l,int lo,int hi){ // subset sum in [lo,hi]?
  if(lo<0)lo=0; if(lo>hi)return false;
  B s; s[0]=1; for(auto&p:l){int m=p.second,k=1;while(m>0){int t=min(k,m);if((long)t*p.first<=hi)s|=s<<(t*p.first);m-=t;k*=2;}}
  for(int i=lo;i<=hi;i++)if(s[i])return true; return false;}
static bool recC(L&l,size_t i,int rem,int a,int b,int C,int leaf){
  if(i==l.size()){ // choose S
    int need=1+rem+(1-leaf);
    int tot=0;for(auto&p:l)tot+=p.first*p.second;
    for(size_t j=0;j<l.size();j++)if(l[j].second&&l[j].first>=need){
      l[j].second--;int R=tot-l[j].first; bool ok=window(l,R-b,a); l[j].second++; if(ok)return true;}
    return false;}
  int m0=l[i].second;
  for(int k=0;k<=m0&&k*l[i].first<=rem;k++){l[i].second=m0-k; bool ok=recC(l,i+1,rem-k*l[i].first,a,b,C,leaf); l[i].second=m0; if(ok)return true;}
  return false;}
bool real(L l,int a,int b,int C){
  for(auto&p:l)if(p.first==1&&p.second){p.second--; bool ok=recC(l,0,C,a,b,C,1);p.second++; if(ok)return true;}
  return recC(l,0,C,a,b,C,0);}
int main(int c,char**v){int n0=atoi(v[1]),n1=atoi(v[2]),step=atoi(v[3]),Cmin=atoi(v[4]);
 for(int n=n0;n<=n1;n+=step){int surv=0;
  for(int C=Cmin;3*C+2<=n;C++)for(int b=C;2*b+C+2<=n;b++){int a=n-2-b-C; int cc=C+1; if(C>1&&2*b<=cc*cc)continue;
   bool bad=false; L w;
   for(int d=2;d<=n&&!bad;d++){L l={{d,n/d}}; if(n%d)l.push_back({n%d,1}); if(!real(l,a,b,C)){bad=true;w=l;}}
   for(int d=2;d<n&&!bad;d++)for(int e=1;e<n&&!bad;e++)if(e!=d)for(int y=1;y<=d&&y*e<=n&&!bad;y++){int R=n-y*e;L l={{e,y}};if(R/d)l.push_back({d,R/d});int r=R%d;
      if(r){if(r==e)l[0].second++;else l.push_back({r,1});} if(!real(l,a,b,C)){bad=true;w=l;}}
   if(!bad){surv++;printf("n=%d S(%d,%d,%d,1)\n",n,a,b,C);}
  } fprintf(stderr,"n=%d surv %d\n",n,surv); fflush(stdout);} }
