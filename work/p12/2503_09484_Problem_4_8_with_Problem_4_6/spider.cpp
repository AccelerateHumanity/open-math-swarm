// Spiders S(a,b,c,1), a>=b>=c>=2: which have a connected partition of every type using few part sizes?
// usage: spider n0 n1 [evenonly]; tests types with <=2 distinct sizes, then <=3 distinct sizes, all parts >=2.
#include <bits/stdc++.h>
using namespace std;
int n; typedef vector<pair<int,int>> Ty; // (size,mult)
static bool fits(const Ty&t,int a,int b,int c){ // leg 1 must be in centre part (parts>=2)
  int k=t.size(); 
  for(int s=0;s<k;s++){ Ty u=t; u[s].second--; int S=n-u[s].first; // rest sum S to be split into A<=a,B<=b,C<=c
    // enumerate C sub-multisets, then B with sum in [S-C-a, b]
    function<bool(int,int,int,int)> rec=[&](int i,int sum,int stage,int C)->bool{
      if(i==k){ if(stage==0) return S-sum<=a+b && rec(0,0,1,sum); return S-C-sum<=a; }
      int lim=stage?b:c; int m=u[i].second;
      for(int x=0;x<=m&&sum+x*u[i].first<=lim;x++){ u[i].second=m-x; if(rec(i+1,sum+x*u[i].first,stage,C)){return true;} }
      u[i].second=m; return false; };
    if(rec(0,0,0,0))return true; }
  return false; }
int main(int argc,char**v){ int n0=atoi(v[1]),n1=atoi(v[2]); bool ev=argc>3;
 for(n=n0;n<=n1;n++){ if(ev&&n%2)continue; vector<Ty> T;
  for(int d=2;d<=n;d++){int r=n%d,q=n/d; if(r==0)T.push_back({{d,q}});}
  for(int x=2;x<=n;x++)for(int y=x+1;y<n;y++)for(int j=1;j*y<n;j++){int R=n-j*y;if(R%x==0)T.push_back({{x,R/x},{y,j}});}
  auto key=[](const Ty&t){int s=0;for(auto&p:t)s+=p.second;return s;};
  stable_sort(T.begin(),T.end(),[&](const Ty&p,const Ty&q){ auto f=[&](const Ty&t){int m=1e9;for(auto&z:t)m=min(m,z.second);return t.size()==1?0:m;}; return f(p)<f(q);});
  vector<array<int,3>> S; 
  for(int c=2;3*c<=n-2;c++){ if(ev&&c%2)continue; for(int b=c;2*b+c<=n-2;b++){int a=n-2-b-c; if(ev&&b%2)continue; S.push_back({a,b,c});}}
  size_t s0=S.size(); 
  vector<array<int,3>> R; vector<int> hits(T.size());
  // move-to-front ordering of killers
  vector<int> ord(T.size()); iota(ord.begin(),ord.end(),0);
  for(auto&s:S){bool ok=true; for(size_t i=0;i<ord.size();i++) if(!fits(T[ord[i]],s[0],s[1],s[2])){ok=false; int z=ord[i]; for(size_t j=i;j>0;j--)ord[j]=ord[j-1]; ord[0]=z; break;} if(ok)R.push_back(s);}
  printf("n=%d triples=%zu survive2=%zu",n,s0,R.size()); for(size_t i=0;i<R.size()&&i<12;i++)printf(" (%d,%d,%d)",R[i][0],R[i][1],R[i][2]); puts(""); fflush(stdout);
 }}
