// Independent run of the construction in greedy/exists_trees with the EXACT parameters
// M = 3*6^L, n = M*L, order o(x) = x/L + M*(x%L). Every invariant is checked separately afterwards.
// usage: proof_construct L   (seeded random starting point for the scan for w)
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**a){int L=atoi(a[1]);long M=3;for(int i=0;i<L;i++)M*=6;int n=M*L;
 vector<int> at(n);vector<char> seen(n,0);
 for(int x=0;x<n;x++){long o=x/L+M*(x%L);if(o>=n||seen[o]){puts("order not a bijection");return 1;}seen[o]=1;at[o]=x;}
 vector<vector<int>> H(n);vector<int> td(n,0);vector<pair<int,int>> T;
 for(int i=0;i+1<n;i++){H[i].push_back(i+1);H[i+1].push_back(i);}
 vector<int> d(n,-1),q;mt19937_64 r(1);size_t maxball=0;
 auto bfs=[&](int s,int R){for(int x:q)d[x]=-1;q.clear();q.push_back(s);d[s]=0;
  for(size_t h=0;h<q.size();h++){int x=q[h];if(d[x]==R)break;for(int y:H[x])if(d[y]<0){d[y]=d[x]+1;q.push_back(y);}}};
 for(int m=1;m<n;m++){int v=at[m];bfs(v,L-1);maxball=max(maxball,q.size());
  int s=r()%m,w=-1;
  for(int j=0;j<m;j++){int x=at[(s+j)%m];if(td[x]<=2){
     if(d[x]<0){w=x;break;}
     if(m<M){puts("claim for the first M vertices FAILS");return 1;}}}
  if(w<0){puts("no w FAILS");return 1;}
  H[v].push_back(w);H[w].push_back(v);td[v]++;td[w]++;T.push_back({v,w});}
 // checks: spanning tree, edge disjoint, degrees, girth
 vector<int> f(n);iota(f.begin(),f.end(),0);function<int(int)> F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};
 bool tree=(int)T.size()==n-1,disj=true;for(auto&e:T){int x=F(e.first),y=F(e.second);if(x==y)tree=false;f[x]=y;if(abs(e.first-e.second)==1)disj=false;}
 size_t D=0;int Td=0;for(int x=0;x<n;x++){D=max(D,H[x].size());Td=max(Td,td[x]);}
 int g=INT_MAX;vector<int> dd(n,-1),p(n);vector<int> Q;
 for(int s=0;s<n;s++){Q.clear();Q.push_back(s);dd[s]=0;p[s]=-1;
  for(size_t h=0;h<Q.size();h++){int x=Q[h];if(2*dd[x]+1>=g||dd[x]>L)break;for(int y:H[x]){if(dd[y]<0){dd[y]=dd[x]+1;p[y]=x;Q.push_back(y);}else if(p[x]!=y)g=min(g,dd[x]+dd[y]+1);}}
  for(int x:Q)dd[x]=-1;}
 printf("L=%d M=%ld n=%d tree=%d disjoint=%d maxdeg=%zu maxdegT=%d girth=%d max|ball(L-1)|=%zu 6^L=%ld\n",L,M,n,tree,disj,D,Td,g,maxball,M/3);
 return !(tree&&disj&&D<=5&&Td<=3&&g>=L);}
