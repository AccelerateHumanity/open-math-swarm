// For S(16,12,2,1): for every partition of 32 a set of cut edges realising it (bit v: edge v - par(v) is cut).
// Vertices: 0..11 leg of length 12 (0 its end), 12 centre, 13 leaf, 14,15 leg of length 2, 16..31 leg of length 16.
// Output order = order of allParts in the Lean file.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int par(int v){return v==14||v==16?12:v-1;}
map<V,unsigned> M; V cur; int cnt=0,miss=0; bool first=true;
void rec(int n,int m){ if(!n){cnt++;auto it=M.find(cur); if(it==M.end())miss++; else {printf("%s%u",first?"":cnt%10==1?",\n":",",it->second);first=false;} return;}
  for(int i=1;i<=min(n,m);i++){cur.push_back(i);rec(n-i,i);cur.pop_back();}}
// masks of one leg (bits lo..hi), one representative for each (multiset of closed parts, open remainder)
vector<unsigned> leg(int lo,int hi){ map<V,unsigned> R; int l=hi-lo+1; for(unsigned m=0;m<(1u<<l);m++){ unsigned c=m<<lo; int s[32]; for(int&x:s)x=1; V z;
   if(lo==1){ int run=1; for(int v=1;v<=12;v++){ if(c>>v&1){z.push_back(run);run=1;} else run++; } sort(z.begin(),z.end()); }
   else { for(int v=hi;v>=lo;v--) if(c>>v&1)z.push_back(s[v]); else s[par(v)]+=s[v]; sort(z.begin(),z.end()); }
   R.emplace(z,c);} vector<unsigned> r; for(auto&x:R)r.push_back(x.second); return r;}
int main(){ auto A=leg(1,12),B=leg(16,31),C=leg(13,15);
  for(unsigned x:A)for(unsigned y:B)for(unsigned w:C){ unsigned c=x|y|w; int s[32]; for(int&q:s)q=1; int t[32],k=0;
   for(int v=31;v;v--) if(c>>v&1)t[k++]=s[v]; else s[par(v)]+=s[v]; t[k++]=s[0]; sort(t,t+k,greater<int>()); M.emplace(V(t,t+k),c);}
  rec(32,32); puts(""); fprintf(stderr,"%d partitions, %d missing\n",cnt,miss);}
