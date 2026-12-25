// zombie damage number; reads graph6 lines; prints n zdmg graph6
// state (z,s,D), zombie to move, s in D not yet added (D = damaged before this survivor position)
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U adj[32]; int d[32][32]; vector<int> gm[32][32];
int main(int c,char**v){string L; bool ord=c>1&&string(v[1])=="cop";
 while(getline(cin,L)){ n=L[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++) if((L[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}
  for(int i=0;i<n;i++){for(int j=0;j<n;j++)d[i][j]=99; d[i][i]=0; vector<int>q{i}; for(size_t h=0;h<q.size();h++)for(int j=0;j<n;j++)if(adj[q[h]]>>j&1&&d[i][j]==99){d[i][j]=d[i][q[h]]+1;q.push_back(j);}}
  for(int z=0;z<n;z++)for(int s=0;s<n;s++){gm[z][s].clear(); if(ord){gm[z][s].push_back(z);} for(int w=0;w<n;w++)if(adj[z]>>w&1&&(ord||d[w][s]==d[z][s]-1))gm[z][s].push_back(w);}
  // V[D][z][s]
  vector<signed char> V((size_t)(1u<<n)*n*n);
  for(long D=(1L<<n)-1;D>=0;D--){ signed char*W=&V[D*n*n]; int pc=__builtin_popcountl(D);
   for(int z=0;z<n;z++)for(int s=0;s<n;s++)W[z*n+s]=pc;
   auto relax=[&](int z,int s){ if(z==s)return pc; if(adj[z]>>s&1)return pc; // capture
     int best=99; bool in=D>>s&1; signed char*X=in?W:&V[(D|1L<<s)*n*n];
     for(int w:gm[z][s]){ int m=X? 0:0; int base=in?pc:pc+1; m=base; U N=adj[s]|1u<<s; for(int t=0;t<n;t++)if(N>>t&1&&t!=w)m=max(m,(int)X[w*n+t]); best=min(best,m);} return best;};
   for(int z=0;z<n;z++)for(int s=0;s<n;s++)if(!(D>>s&1))W[z*n+s]=relax(z,s);
   bool ch=true; while(ch){ch=false; for(int z=0;z<n;z++)for(int s=0;s<n;s++)if(D>>s&1){int r=relax(z,s); if(r!=W[z*n+s]){W[z*n+s]=r;ch=true;}}}
  }
  int best=99; for(int z=0;z<n;z++){int m=0; for(int s=0;s<n;s++)m=max(m,(int)V[z*n+s]); best=min(best,m);}
  printf("%d %d %s\n",n,best,L.c_str()); fflush(stdout);
 }}
