// for (n,t): does a "P3 gadget" exist? b=0, a,c nonadjacent neighbours of b, S independent,
// S disjoint from N[a,b,c], N(a)|N(c) minus b inside N[S].
#include <bits/stdc++.h>
using namespace std;
int n,t;vector<int>E;
bool adj(int x,int y){int d=((x-y)%n+n)%n;for(int e:E)if(d==e)return true;return false;}
bool rec(vector<int>&need,vector<int>&S,vector<char>&forb){
  int best=-1,bc=99;vector<int>bo;
  for(int u:need){bool cov=false;for(int s:S)if(s==u||adj(s,u)){cov=true;break;}if(cov)continue;
    vector<int>o;auto tr=[&](int x){if(forb[x])return;for(int s:S)if(adj(s,x))return;o.push_back(x);};
    tr(u);for(int e:E)tr((u+e)%n);
    if((int)o.size()<bc){bc=o.size();best=u;bo=o;}}
  if(best<0)return true;
  for(int x:bo){S.push_back(x);if(rec(need,S,forb))return true;S.pop_back();}
  return false;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);
 for(n=lo;n<=hi;n++){vector<int>bad;for(t=2;t<n;t++){set<int>es={1,n-1,t,n-t,t-1,n-t+1};E.assign(es.begin(),es.end());
  bool ok=false;
  for(int a:E){for(int cc:E)if(a<cc&&!adj(a,cc)){vector<char>f(n,0);for(int q:{0,a,cc}){f[q]=1;for(int e:E)f[(q+e)%n]=1;}
    set<int>nd;for(int q:{a,cc})for(int e:E)if((q+e)%n)nd.insert((q+e)%n);vector<int>need(nd.begin(),nd.end()),S;
    if(rec(need,S,f)){ok=true;break;}}if(ok)break;}
  if(!ok)bad.push_back(t);}
  if(bad.size()){printf("%d:",n);for(int b:bad)printf(" %d",b);puts("");fflush(stdout);}}}
