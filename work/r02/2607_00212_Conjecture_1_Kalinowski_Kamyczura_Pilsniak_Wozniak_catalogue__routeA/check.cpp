// Reads graph6 lines; for every admissible graph searches a strong majority 4-edge-colouring by backtracking.
// mode 0: the paper's condition.  mode 1: additionally at most (d-1)/2 edges of a colour at each vertex of
// odd degree >=3 and at most d/2 at each vertex of even degree >=4.  Prints graphs without a colouring.
#include <bits/stdc++.h>
using namespace std;
int n,m; int eu[200],ev[200]; vector<int> adj[200]; int cap_[200],cnt[200][4],col[200]; int vc[70][4],vcap[70],deg_[70];
long long nodes,lim=20000000; 
bool rec(int k,int used){ if(k==m) return true; if(++nodes>lim) return false;
 for(int c=0;c<4&&c<=used;c++){ int u=eu[k],v=ev[k]; if(vc[u][c]>=vcap[u]||vc[v][c]>=vcap[v]) continue;
  bool ok=true; for(int f:adj[k]) if(cnt[f][c]>=cap_[f]){ok=false;break;} if(!ok) continue;
  for(int f:adj[k]) cnt[f][c]++; vc[u][c]++;vc[v][c]++; col[k]=c;
  if(rec(k+1,max(used,c+1))) return true;
  for(int f:adj[k]) cnt[f][c]--; vc[u][c]--;vc[v][c]--; }
 return false;}
int main(int ac,char**av){ int mode=atoi(av[1]); string s; long long tot=0,adm=0,bad=0,unk=0;
 while(getline(cin,s)){ tot++; n=s[0]-63; vector<vector<int>> A(n,vector<int>(n,0)); int b=0; memset(deg_,0,sizeof deg_);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++) if((s[1+b/6]-63)>>(5-b%6)&1){A[i][j]=A[j][i]=1;deg_[i]++;deg_[j]++;}
  bool ok=true; for(int i=0;i<n;i++) if(deg_[i]==2) for(int j=0;j<n;j++) if(A[i][j]&&deg_[j]==1) ok=false;
  if(!ok) continue; adm++;
  // order edges: greedy most constrained
  vector<pair<int,int>> E; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(A[i][j]) E.push_back({i,j}); m=E.size();
  vector<int> un(n,0); vector<char> us(m,0);
  for(int k=0;k<m;k++){ int best=-1,bs=-1; for(int e=0;e<m;e++) if(!us[e]){ int a=E[e].first,c=E[e].second; int sc=(un[a]+un[c])*100/(deg_[a]+deg_[c]); if(sc>bs){bs=sc;best=e;} } us[best]=1; eu[k]=E[best].first; ev[k]=E[best].second; un[eu[k]]++;un[ev[k]]++; }
  for(int k=0;k<m;k++){ adj[k].clear(); for(int f=0;f<m;f++) if(f!=k&&(eu[f]==eu[k]||eu[f]==ev[k]||ev[f]==eu[k]||ev[f]==ev[k])) adj[k].push_back(f); cap_[k]=(deg_[eu[k]]+deg_[ev[k]])/2-1; if(deg_[eu[k]]+deg_[ev[k]]==2)cap_[k]=0; }
  for(int i=0;i<n;i++){ int d=deg_[i]; vcap[i]= (mode==0||d<=2)?1000: (d%2? (d-1)/2 : d/2); }
  memset(cnt,0,sizeof cnt); memset(vc,0,sizeof vc); nodes=0;
  if(!rec(0,0)){ if(nodes>lim){unk++; cout<<"UNK "<<s<<"\n";} else {bad++; cout<<"BAD "<<s<<"\n";} } }
 cerr<<"mode "<<mode<<" total "<<tot<<" admissible "<<adm<<" bad "<<bad<<" unknown "<<unk<<endl; }
