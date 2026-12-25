// theta-vertex-critical filter via inclusion-exclusion clique-cover counting; prints n theta alpha g g6
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstring>
#include <iostream>
using namespace std; typedef long long L; typedef __int128 LL;
int n; int adj[12]; L c[1024]; 
// covers of W by k cliques: sum_{S sub W} (-1)^{|W-S|} c(S)^k, c(S)=#cliques in S incl. empty
bool cov(int W,int k){LL s=0;for(int S=W;;S=(S-1)&W){LL p=1;for(int i=0;i<k;i++)p*=c[S];s+=(__builtin_popcount(W^S)&1)?-p:p;if(!S)break;}return s>0;}
int main(){string s;long tot=0;while(getline(cin,s)){tot++;n=s[0]-63;memset(adj,0,sizeof adj);int b=0;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if(((s[1+b/6]-63)>>(5-b%6))&1){adj[i]|=1<<j;adj[j]|=1<<i;}
 int F=(1<<n)-1;c[0]=1;for(int S=1;S<=F;S++){int v=31-__builtin_clz(S);int R=S^(1<<v);c[S]=c[R]+c[R&adj[v]];}
 int t=1;while(!cov(F,t))t++;
 bool ok=true;for(int v=0;v<n&&ok;v++)if(n>1&&!cov(F^(1<<v),t-1))ok=false;
 if(!ok)continue;
 int al=0;vector<char>ind(F+1);ind[0]=1;for(int S=1;S<=F;S++){int v=31-__builtin_clz(S),R=S^(1<<v);ind[S]=ind[R]&&!(R&adj[v]);if(ind[S])al=max(al,__builtin_popcount(S));}
 int g=1;for(;;g++){ // worklist deletion
  vector<char>dead(F+1,1);vector<int>q;
  auto good=[&](int D){for(int v=0;v<n;v++)if(!(D>>v&1)){bool r=false;for(int u=0;u<n;u++)if((D>>u&1)&&(adj[u]>>v&1)&&!dead[D-(1<<u)+(1<<v)])r=true;if(!r)return false;}return true;};
  for(int D=0;D<=F;D++)if(__builtin_popcount(D)==g)dead[D]=0;
  for(int D=0;D<=F;D++)if(__builtin_popcount(D)==g)q.push_back(D);
  while(!q.empty()){int D=q.back();q.pop_back();if(dead[D]||good(D))continue;dead[D]=1;
   for(int v=0;v<n;v++)if(D>>v&1)for(int u=0;u<n;u++)if(!(D>>u&1)&&(adj[u]>>v&1))q.push_back(D-(1<<v)+(1<<u));}
  if(count(dead.begin(),dead.end(),0))break;}
 printf("%d %d %d %d %s\n",n,t,al,g,s.c_str());}
 fprintf(stderr,"read %ld\n",tot);}
