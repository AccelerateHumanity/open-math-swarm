#include "atu.h"
int main(int c,char**v){int N=atoi(v[1]);long long lim=c>2?atoll(v[2]):1;vector<M> cur;M A;A.n=2;A.a[0][0]=A.a[0][1]=A.a[1][0]=1;A.a[1][1]=-1;cur.push_back(A);Holes h;
 for(int n=3;n<=N;n++){unordered_set<u64> seen;vector<M> nx;for(auto&C:cur)extend(C,[&](const M&A){if(seen.insert(inv(A)).second)nx.push_back(A);return true;});
  long long bad=0,mn=1e18,nodes=0;map<long long,int> hist;M arg;for(auto&A:nx){M B;if(!inv2(A,B)){puts("INV?");pr(A);continue;}long long k=h.run(B,lim);nodes=max(nodes,h.nodes);hist[k]++;if(k<mn){mn=k;arg=A;}if(!k){bad++;printf("COUNTEREXAMPLE ");pr(A);}}
  printf("n=%d classes %zu bad %lld min count %lld maxnodes %lld\n",n,nx.size(),bad,mn,nodes);pr(arg);int q=0;for(auto&p:hist){printf(" %lld:%d",p.first,p.second);if(++q>12)break;}puts("");fflush(stdout);cur=nx;}}
