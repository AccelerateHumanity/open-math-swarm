// For the 25-vertex tree, find for every partition of 25 a set of cut edges realising it.
// Vertices 0..12 path (12 = hub a), 13,14 leaves at 12, 15 = hub b adjacent to 12, 16 leaf at 15, 17..24 path from 15.
// Bit v of a mask: the edge from v to par(v) is cut. Output order = order of allParts in the Lean file.
#include <bits/stdc++.h>
using namespace std; 
int par(int v){return v<=13?max(v-1,0):v==14||v==15?12:v==16||v==17?15:v-1;}
map<vector<int>,int> M; vector<int> cur; bool first=true; int cnt=0,miss=0;
void rec(int n,int m){if(!n){cnt++;auto it=M.find(cur);if(it==M.end())miss++;else printf("%s%d",first?"":",",it->second),first=false;return;}
 for(int i=1;i<=min(n,m);i++){cur.push_back(i);rec(n-i,i);cur.pop_back();}}
int main(){for(int m=0;m<(1<<24);m++){int c=m<<1;int s[25];for(int&x:s)x=1;vector<int>t;for(int v=24;v;v--)if(c>>v&1)t.push_back(s[v]);else s[par(v)]+=s[v];t.push_back(s[0]);
 if(!M.empty()&&0)break; sort(t.rbegin(),t.rend());M.emplace(t,c);}
 rec(25,25);puts("");fprintf(stderr,"%d partitions, %d missing\n",cnt,miss);}
