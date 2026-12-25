// read graph6; if claw-free subcubic, test (1,2,2,2,2)-packing colorability via backtracking
#include <bits/stdc++.h>
using namespace std;
int n; vector<int> adj[64]; int dist[64][64]; int col[64]; vector<int> order_;
bool rec(int idx){
  if(idx==n) return true; int v=order_[idx];
  for(int c=0;c<5;c++){ bool ok=true;
    for(int u=0;u<n&&ok;u++) if(u!=v && col[u]==c){ int need = c==0?1:2; if(dist[u][v]<=need) ok=false; }
    if(ok){ col[v]=c; if(rec(idx+1)) return true; col[v]=-1; } }
  return false;
}
int main(){ string s; long long cnt=0,cf=0;
 while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; for(int i=0;i<n;i++)adj[i].clear();
  int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=1+k/6, bit=5-k%6; if(((s[byte]-63)>>bit)&1){adj[i].push_back(j);adj[j].push_back(i);} k++; }
  cnt++; bool claw=false;
  for(int v=0;v<n&&!claw;v++) if(adj[v].size()==3){ int a=adj[v][0],b=adj[v][1],c=adj[v][2];
    auto A=[&](int x,int y){return find(adj[x].begin(),adj[x].end(),y)!=adj[x].end();};
    if(!A(a,b)&&!A(a,c)&&!A(b,c)) claw=true; }
  if(claw) continue; cf++;
  for(int i=0;i<n;i++){ for(int j=0;j<n;j++) dist[i][j]=1000; dist[i][i]=0; queue<int> q; q.push(i); while(!q.empty()){int x=q.front();q.pop(); for(int y:adj[x]) if(dist[i][y]>dist[i][x]+1){dist[i][y]=dist[i][x]+1;q.push(y);}}}
  // BFS order
  order_.clear(); vector<int> seen(n,0); for(int st=0;st<n;st++) if(!seen[st]){ queue<int> q;q.push(st);seen[st]=1; while(!q.empty()){int x=q.front();q.pop();order_.push_back(x); for(int y:adj[x]) if(!seen[y]){seen[y]=1;q.push(y);}}}
  for(int i=0;i<n;i++) col[i]=-1;
  if(!rec(0)){ printf("FAIL %s\n",s.c_str()); fflush(stdout);} }
 fprintf(stderr,"total %lld clawfree %lld\n",cnt,cf);
}
