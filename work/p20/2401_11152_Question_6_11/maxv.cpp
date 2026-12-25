// Exact decision: is there a connected closed 4-dim triangulation with n pentachora and f_0 >= k ?   (writeup, section 4)
// State: multiset of colour-multisets of the unglued facets of a connected partial triangulation, number c of colours, number r
// of pentachora still to be added.
#include <bits/stdc++.h>
using namespace std; typedef array<int,5> P; typedef unsigned M; typedef vector<pair<M,int>> S;
int n,k; long long nodes=0; vector<P> A,W; set<vector<int>> dead;
M fac(const P&p,int i){M m=0;for(int j=0;j<5;j++)if(j!=i)m=m*32+p[j];return m;}
void add(S&s,M m,int d){auto it=lower_bound(s.begin(),s.end(),make_pair(m,INT_MIN));
  if(it!=s.end()&&it->first==m){it->second+=d;if(!it->second)s.erase(it);}else s.insert(it,{m,d});}
bool rec(const S&s,int c){ nodes++; int r=n-(int)A.size();
  if(s.empty()){ if(r==0&&c>=k){W=A;return true;} return false;}
  int odd=0,best=-1; for(int i=0;i<(int)s.size();i++)if(s[i].second&1){odd++;if(best<0)best=i;}
  if(odd>5*r||c+r<k)return false;
  if(r==0)  { if(c>=k){W=A;return true;} return false;}          // all multiplicities even: glue everything up
  vector<int> key{c,r};for(auto&x:s){key.push_back(x.first);key.push_back(x.second);}
  if(dead.count(key))return false;
  if(best<0)best=0; M f=s[best].first;
  if(s[best].second>=2){S t=s;add(t,f,-2);if(rec(t,c))return true;}   // glued to another unglued facet present
  for(int x=c;x>=0;x--){                                             // glued to a new pentachoron, 5th vertex coloured x
    if(x<c&&c+r-1<k)break;
    P p;M g=f;for(int j=3;j>=0;j--){p[j]=g%32;g/=32;}p[4]=x;sort(p.begin(),p.end());
    S t=s;for(int i=0;i<5;i++)add(t,fac(p,i),1);add(t,f,-2);
    A.push_back(p);bool b=rec(t,max(c,x+1));A.pop_back();if(b)return true;}
  dead.insert(key);return false;}
int main(int a,char**v){int N=atoi(v[1]);
  P st[7]={{0,0,0,0,0},{0,0,0,0,1},{0,0,0,1,1},{0,0,0,1,2},{0,0,1,1,2},{0,0,1,2,3},{0,1,2,3,4}};int sc[7]={1,2,2,3,3,4,5};
  for(n=2;n<=N;n+=2)for(k=n+4;k>=1;k--){nodes=0;dead.clear();bool ok=false;
    for(int s=0;s<7&&!ok;s++){S o;for(int i=0;i<5;i++)add(o,fac(st[s],i),1);A={st[s]};ok=rec(o,sc[s]);}
    printf("n=%d k=%d: %s  nodes %lld\n",n,k,ok?"EXISTS":"none",nodes);
    if(ok){for(auto&p:W){printf("[");for(int x:p)printf("%d ",x);printf("] ");}puts("");}
    fflush(stdout);if(ok)break;}}
