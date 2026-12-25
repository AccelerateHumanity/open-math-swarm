// Exhaustive: all maximal I_0-free 2->1 hypergraphs on n vertices (each head gets a full star
// or the three pairs of a triple); is each properly 3-colourable? Head 0 is fixed up to relabelling.
// Every I_0-free hypergraph on n>=5 vertices is contained in one of these. Colourings up to colour names.
#include <bits/stdc++.h>
using namespace std; int n; typedef array<uint64_t,6> B; vector<vector<B>> C; long long cnt=0,bad=0,no2=0;
B two;
void rec(int e,B m){ if(e==n){cnt++; uint64_t o=0,t=0; for(int i=0;i<6;i++){o|=m[i];t|=m[i]&two[i];} bad+=!o; no2+=!t; return;}
 for(auto&c:C[e]){B q; for(int i=0;i<6;i++)q[i]=m[i]&c[i]; rec(e+1,q);} }
int main(int a,char**v){ n=atoi(v[1]); vector<vector<int>> F; vector<int> f(n);
 function<void(int,int)> g=[&](int i,int m){ if(i==n){F.push_back(f);return;} for(int c=0;c<=min(m,2);c++){f[i]=c;g(i+1,max(m,c+1));}}; g(0,0);
 two={}; for(size_t k=0;k<F.size();k++) if(*max_element(F[k].begin(),F[k].end())<2) two[k/64]|=1ull<<(k%64);
 C.resize(n); for(int e=0;e<n;e++){ vector<vector<pair<int,int>>> K; vector<int> o; for(int i=0;i<n;i++)if(i!=e)o.push_back(i);
  for(int x:o){vector<pair<int,int>>p; for(int y:o)if(y!=x)p.push_back({x,y}); K.push_back(p);}
  for(int i=0;i<n-1;i++)for(int j=i+1;j<n-1;j++)for(int k=j+1;k<n-1;k++)K.push_back({{o[i],o[j]},{o[i],o[k]},{o[j],o[k]}});
  if(e==0) K={K[0],K[n-1]};
  for(auto&p:K){B b={}; for(size_t k=0;k<F.size();k++){bool ok=1; for(auto&[x,y]:p) if(F[k][x]==F[k][e]&&F[k][y]==F[k][e])ok=0; if(ok)b[k/64]|=1ull<<(k%64);} C[e].push_back(b);} }
 B m; m.fill(0); for(size_t k=0;k<F.size();k++)m[k/64]|=1ull<<(k%64); rec(0,m);
 printf("n=%d configs(head 0 normalised)=%lld not2col=%lld not3col=%lld\n",n,cnt,no2,bad);}
