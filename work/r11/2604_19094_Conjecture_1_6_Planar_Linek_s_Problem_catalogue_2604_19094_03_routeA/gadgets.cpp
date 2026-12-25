// stdin: graph6 connected planar graphs. Output: distinct matrices p q r s with one representative (g6 v w).
// v = attaching vertex (inner root), w = new root.  p: v,w both absent; q: v only; r: w only; s: both.
#include <bits/stdc++.h>
using namespace std; typedef array<int,4> A;
int main(){string g;map<A,string> best;while(getline(cin,g)){int n=g[0]-63;vector<int> adj(n,0);int k=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++){int b=((g[1+k/6]-63)>>(5-k%6))&1;if(b){adj[i]|=1<<j;adj[j]|=1<<i;}}
 vector<int> is;for(int m=0;m<(1<<n);m++){bool ok=1;for(int i=0;i<n&&ok;i++)if(m>>i&1&&adj[i]&m)ok=0;if(ok)is.push_back(m);}
 for(int v=0;v<n;v++)for(int w=0;w<n;w++){A c={0,0,0,0};for(int m:is)c[(m>>v&1)+2*(m>>w&1)]++;
  if(!best.count(c))best[c]=g+" "+to_string(v)+" "+to_string(w);}}
 for(auto&x:best)printf("%d %d %d %d %s\n",x.first[0],x.first[1],x.first[2],x.first[3],x.second.c_str());}
