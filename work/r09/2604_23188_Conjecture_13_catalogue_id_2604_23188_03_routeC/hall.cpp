// For every binary word of length n: distinct abelian squares as edges between a-count i and b-count j.
// Reports min over words of (squares - F), whether each i<=(A+2)/4 (j<=(B+2)/4) is hit, and Hall failures.
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
#include <string>
#include <map>
#include <numeric>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]);long long miss=0,hall=0,tot=0,ineq=0;int shown=0,sh2=0;int mn=99,mnineq=99;
 for(long x=0;x<(1L<<(n-1));x++){int f[64]={0};for(int i=0;i<n;i++)f[i+1]=f[i]+((x>>i)&1);int B=f[n],A=n-B;if(A<4||B<4)continue;tot++;
  int qa=(A+2)/4,qb=(B+2)/4;set<pair<int,long>>S;vector<pair<int,int>>E;set<pair<int,int>>V;
  for(int m=1;2*m<=n;m++)for(int s=0;s+2*m<=n;s++)if(f[s]+f[s+2*m]==2*f[s+m]){long u=(x>>s)&((1L<<(2*m))-1);if(S.insert({m,u}).second){int j=f[s+m]-f[s];E.push_back({m-j,j});V.insert({m-j,j});}}
  mn=min(mn,(int)S.size()-qa-qb);mnineq=min(mnineq,(int)V.size()-qa-qb);
  vector<int>p(qa+qb+1),cnt(qa+qb+1,0),e(qa+qb+1,0),half(qa+qb+1,0);iota(p.begin(),p.end(),0);
  auto fd=[&](int a){while(p[a]!=a)a=p[a];return a;};
  vector<char>hit(qa+qb+1,0);
  for(auto&t:E){int a=(t.first>=1&&t.first<=qa)?t.first:0,b=(t.second>=1&&t.second<=qb)?qa+t.second:0;if(a)hit[a]=1;if(b)hit[b]=1;if(a&&b)p[fd(a)]=fd(b);}
  for(auto&t:E){int a=(t.first>=1&&t.first<=qa)?t.first:0,b=(t.second>=1&&t.second<=qb)?qa+t.second:0;if(a)e[fd(a)]++;else if(b)e[fd(b)]++;}
  bool ms=0,hf=0;for(int k=1;k<=qa+qb;k++){cnt[fd(k)]++;if(!hit[k])ms=1;}
  for(int k=1;k<=qa+qb;k++)if(p[k]==k&&e[k]<cnt[k])hf=1;
  auto pr=[&](const char*q){printf("%s ",q);for(int i=0;i<n;i++)putchar('a'+((x>>i)&1));printf(" A%d B%d sq%d F%d:",A,B,(int)S.size(),qa+qb);for(auto&t:E)printf(" %d,%d",t.first,t.second);puts("");};
  if(ms){miss++;if(shown++<6)pr("miss");}
  if(hf){hall++;if(!ms&&sh2++<8)pr("hall");}
 }
 printf("n=%d words=%lld minsq-F=%d minineq-F=%d miss=%lld hallfail=%lld\n",n,tot,mn,mnineq,miss,hall);}
