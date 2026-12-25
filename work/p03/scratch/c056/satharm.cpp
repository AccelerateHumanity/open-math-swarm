// read graph6, connected, maxdeg<=4; test mu*(G) <= H(G), mu* = min maximal matching
#include <bits/stdc++.h>
using namespace std;
int n,m; vector<pair<int,int>> E; int deg[64]; vector<int> inc[64];
int best; bool matched[64];
int cntUncov(){ // lower bound: number of uncovered edges / max cover per matching edge
  return 0;}
void rec(int sz){
  if(sz>=best) return;
  // find an uncovered edge
  int e=-1;
  for(int i=0;i<m;i++){ if(!matched[E[i].first]&&!matched[E[i].second]){e=i;break;} }
  if(e<0){best=sz;return;}
  int u=E[e].first,v=E[e].second;
  // some edge incident to u or v with both ends free must be in M
  for(int w: {u,v}) for(int f: inc[w]){ int a=E[f].first,b=E[f].second; if(matched[a]||matched[b]) continue;
     if(w==v && (a==u||b==u)) continue; // edge uv counted once
     matched[a]=matched[b]=1; rec(sz+1); matched[a]=matched[b]=0; }
}
int main(){ string s; long long cnt=0; double worst=-1e9;
 while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; E.clear(); for(int i=0;i<n;i++){deg[i]=0;inc[i].clear();}
  int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=1+k/6, bit=5-k%6; if(((s[byte]-63)>>bit)&1){E.push_back({i,j});deg[i]++;deg[j]++;} k++; }
  m=E.size(); for(int i=0;i<m;i++){inc[E[i].first].push_back(i);inc[E[i].second].push_back(i);}
  double H=0; for(auto&p:E) H+=2.0/(deg[p.first]+deg[p.second]);
  // greedy maximal matching upper bound to prune: if any maximal matching <= H then fine? no: mu* is min, need mu*>H. quick: greedy gives upper bound on mu*
  // compute mu* only if possible: mu* <= greedy; if greedy <= H+1e-9 -> fine
  memset(matched,0,sizeof matched); int g=0; for(auto&p:E) if(!matched[p.first]&&!matched[p.second]){matched[p.first]=matched[p.second]=1;g++;}
  cnt++;
  if(g<=H+1e-9){ // try a few random orders
    double d=g-H; if(d>worst){} continue;}
  bool ok=false;
  for(int t=0;t<30&&!ok;t++){ vector<int> ord(m); iota(ord.begin(),ord.end(),0); shuffle(ord.begin(),ord.end(),mt19937(t)); memset(matched,0,sizeof matched); int gg=0; for(int i:ord){auto&p=E[i]; if(!matched[p.first]&&!matched[p.second]){matched[p.first]=matched[p.second]=1;gg++;}} if(gg<=H+1e-9) ok=true;}
  if(ok) continue;
  memset(matched,0,sizeof matched); best=g; rec(0);
  if(best>H+1e-9){ printf("CE %s mu*=%d H=%.4f\n",s.c_str(),best,H); fflush(stdout);}
  if(best-H>worst){worst=best-H; fprintf(stderr,"worst %s %d %.4f\n",s.c_str(),best,H);}
 }
 fprintf(stderr,"done %lld worst %.4f\n",cnt,worst);
}
