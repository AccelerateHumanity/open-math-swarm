// Exact decision "is f_0 >= K possible with n pentachora?", organised differently from maxv.cpp: only the n-1 gluings of a spanning
// tree of the dual graph are made; the other facets stay open with their multiplicities, and at the end every facet colour (multiset
// of 4 vertex colours) must be open an even number of times. A partial tree P inside a connected closed T: if a colour is open an odd
// number of times in P, some copy is glued in T to a pentachoron outside P, so branch on that one; otherwise branch on all open colours.
#include <bits/stdc++.h>
using namespace std; typedef unsigned M; typedef map<M,int> S; int K; long long cnt; unordered_set<string> dead;
M code(vector<int> a){sort(a.begin(),a.end());M m=0;for(int x:a)m=m*32+x;return m;}
void put(S&s,M m,int d){auto it=s.emplace(m,0).first;it->second+=d;if(it->second<0)abort();if(!it->second)s.erase(it);}
void pent(S&s,const vector<int>&p){for(int i=0;i<5;i++){auto q=p;q.erase(q.begin()+i);put(s,code(q),1);}}
bool rec(int r,int c,const S&s){cnt++;
  int odd=0;M f0=0;for(auto&x:s)if(x.second&1){odd++;f0=x.first;}
  if(odd>5*r||c+r<K)return false; if(!r)return true;
  string key{(char)r,(char)c};for(auto&x:s){key.append((const char*)&x.first,4);key.push_back((char)x.second);}
  if(dead.count(key))return false;
  vector<M> todo; if(odd)todo={f0}; else for(auto&x:s)todo.push_back(x.first);
  for(M f:todo)for(int x=c;x>=0;x--){ if(x<c&&c+r-1<K)break;
    vector<int>p;M g=f;for(int j=0;j<4;j++){p.push_back(g%32);g/=32;}p.push_back(x);
    S t=s;pent(t,p);put(t,f,-2);if(rec(r-1,max(c,x+1),t))return true;}
  dead.insert(key);return false;}
int main(){int b[][2]={{2,5},{2,6},{4,6},{4,7},{6,7},{6,8},{8,8},{8,9},{10,9},{10,10},{12,11},{12,12}};
  vector<vector<int>> st={{0,0,0,0,0},{0,0,0,0,1},{0,0,0,1,1},{0,0,0,1,2},{0,0,1,1,2},{0,0,1,2,3},{0,1,2,3,4}};
  for(auto&q:b){K=q[1];bool ok=false;cnt=0;dead.clear();
    for(auto&p:st){S o;pent(o,p);if(rec(q[0]-1,p[4]+1,o)){ok=true;break;}}
    printf("n=%d f0>=%d: %s (%lld nodes)\n",q[0],K,ok?"exists":"none",cnt);fflush(stdout);}}
