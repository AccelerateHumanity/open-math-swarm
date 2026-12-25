// Definition-level exhaustive check for S(16,12,2,1): run over all 2^31 edge deletions of the tree, record the sorted
// component sizes, and compare the set of types obtained with the list of all partitions of 32.
// Leg contributions are combined by brute force: a leg of length l with a cut set gives closed parts + open remainder.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
static void parts(int n,int m,V&c,vector<V>&o){ if(!n){o.push_back(c);return;} for(int q=min(n,m);q;q--){c.push_back(q);parts(n-q,q,c,o);c.pop_back();}}
int main(int ac,char**av){ int legs[4]={16,12,2,1}; if(ac>4)for(int i=0;i<4;i++)legs[i]=atoi(av[i+1]); int n=1;for(int l:legs)n+=l;
 set<pair<V,int>> cur; cur.insert({V(),1});
 for(int l:legs){ set<pair<V,int>> leg; // (closed parts sorted, vertices joined to the centre)
  for(unsigned m=0;m<(1u<<l);m++){ // bit i: edge between vertex i and i+1 deleted (0 = centre)
   V c;int open=0,run=0;bool first=true; for(int i=0;i<l;i++){ if(m>>i&1){ if(first){open=run;first=false;} else c.push_back(run); run=0;} run++; }
   if(first)open=run; else c.push_back(run); sort(c.begin(),c.end()); leg.insert({c,open}); }
  set<pair<V,int>> nx; for(auto&x:cur)for(auto&y:leg){V z;merge(x.first.begin(),x.first.end(),y.first.begin(),y.first.end(),back_inserter(z));nx.insert({z,x.second+y.second});}
  cur.swap(nx); }
 set<V> types; for(auto&x:cur){V z=x.first;z.push_back(x.second);sort(z.begin(),z.end());types.insert(z);}
 vector<V> P;V c;parts(n,n,c,P); int miss=0; for(auto p:P){sort(p.begin(),p.end());if(!types.count(p)){if(!miss++){for(int q:p)printf("%d ",q);puts("missing");}}}
 printf("n=%d partitions %zu, types obtained %zu, missing %d\n",n,P.size(),types.size(),miss);}
