// Skew version: ordered system, requirement only for i<j (order positions). Local search over orders.
// usage: skew a b N iters seed [edges]; no edges => random graphs forever
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937_64 rng;
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]),N=atoi(v[3]);long iters=atol(v[4]);rng.seed(atoi(v[5]));int G=0;
 for(int rep=0;;rep++){set<U>S;if(c>6)for(int i=6;i+1<c;i+=2)S.insert(1u<<atoi(v[i])|1u<<atoi(v[i+1]));else{int e=2+rng()%8;while((int)S.size()<e){int x=rng()%N,y=rng()%N;if(x!=y)S.insert(1u<<x|1u<<y);}}
 vector<pair<U,U>>P;vector<char>bad(1u<<N,0);bad[0]=1;for(U C:S){bad[C]=1;bad[C&-C]=1;bad[C&(C-1)]=1;
  for(U A=0;A<(1u<<N);A++)if((A&C)==C&&__builtin_popcount(A)==a)for(U B=0;B<(1u<<N);B++)if((A&B)==C&&__builtin_popcount(B)==b)P.push_back({A,B});}
 int n=P.size();vector<int>o;vector<char>in(n,0);vector<long>tabu(n,0);size_t best=0;vector<int>bo;
 for(long t=1;t<=iters;t++){int bc=99,bv=-1,bp=0,ties=0;for(int q=0;q<30;q++){int x=rng()%n;if(in[x]||tabu[x]>t)continue;int m=o.size();
   // position p: elements before p must satisfy A_o∩B_x good; after: A_x∩B_o good
   int cost=0;for(int j=0;j<m;j++)cost+=bad[P[x].first&P[o[j]].second];int mc=cost,mp=0;
   for(int j=0;j<m;j++){cost-=bad[P[x].first&P[o[j]].second];cost+=bad[P[o[j]].first&P[x].second];if(cost<mc||(cost==mc&&rng()%2)){mc=cost;mp=j+1;}}
   if(mc<bc||(mc==bc&&rng()%++ties==0)){if(mc<bc)ties=1;bc=mc;bv=x;bp=mp;}}
   if(bv<0||(bc>1&&rng()%50)||(bc>2))continue;
   vector<int>no;for(int j=0;j<=(int)o.size();j++){if(j==bp)no.push_back(bv);if(j<(int)o.size()){bool k=j<bp?bad[P[o[j]].first&P[bv].second]:bad[P[bv].first&P[o[j]].second];if(k){in[o[j]]=0;tabu[o[j]]=t+5+rng()%20;}else no.push_back(o[j]);}}
   o=no;in[bv]=1;if(o.size()>best){best=o.size();bo=o;}}
 if((int)best>G||c>6){G=best;printf("rep %d best %zu edges",rep,best);for(U s:S)printf(" %d%d",__builtin_ctz(s),31-__builtin_clz(s));puts("");
  if(getenv("SHOW"))for(int x:bo){for(int i=0;i<N;i++)putchar(".ABC"[(P[x].first>>i&1)+2*(P[x].second>>i&1)]);puts("");}fflush(stdout);}
 if(c>6)break;}}
