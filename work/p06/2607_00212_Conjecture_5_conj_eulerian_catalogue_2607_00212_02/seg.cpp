// Search tree: a run of k consecutive tour visits (distance exactly 1), each run vertex with >=2 visits known.
// Arcs known mod 3 only. Prints number of unsolvable configurations per k. arg: m mod 3, max #reversals, kmax
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,2>> W; // (vertex, arc residue to next in {0,1,2})
int R,MAXD;
bool good(const W&T){ int n=T.size(); int m=0; static int tm[64]; 
  for(int i=0;i<n;i++){tm[i]=m; m+=T[i][1]==0?3:T[i][1]+3;} // representatives 3,4,5
  // candidate edges: before/after each visit
  auto ok=[&](int p,int q,int i,bool after){ // p edge is adjacent to visit i
    int k=((q-p)%m+m)%m;
    auto col=[&](int e){int j=((e-p)%m+m)%m; return j<=k? j%3:(m-j)%3;};
    for(int x=0;x<n;x++) if(x!=i&&T[x][0]==T[i][0]) if(col(tm[x])!=1&&col((tm[x]+1)%m)!=1) return true;
    return false;};
  for(int i=0;i<n;i++)for(int a=0;a<2;a++){int p=(tm[i]+a)%m;
    for(int j=0;j<n;j++)for(int b=0;b<2;b++){int q=(tm[j]+b)%m; int k=((q-p)%m+m)%m; if(k==0||(2*k-m)%3)continue;
      if(ok(p,q,i,a)&&ok(q,p,j,b))return true;}}
  return false;}
W canon(const W&T){int n=T.size();W best;for(int d=0;d<2;d++){W U(n);if(!d)U=T;else for(int i=0;i<n;i++)U[i]={T[n-1-i][0],T[((n-2-i)%n+n)%n][1]};
  for(int r=0;r<n;r++){W X(U.begin()+r,U.end());X.insert(X.end(),U.begin(),U.begin()+r);if(best.empty()||X<best)best=X;}}return best;}
int solv(const W&T0){ set<W> seen; vector<W> cur{canon(T0)}; seen.insert(cur[0]); 
  for(int d=0;;d++){ for(auto&x:cur)if(good(x))return d; if(d==MAXD||cur.empty())return -1;
    vector<W> nx; for(auto&T:cur){int n=T.size();for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(T[i][0]==T[j][0]){
      W U=T; for(int t=i+1;t<j;t++)U[t][0]=T[i+j-t][0]; for(int t=i;t<j;t++)U[t][1]=T[i+j-1-t][1];
      U=canon(U); if(seen.insert(U).second)nx.push_back(U);}} cur=nx;}}
string show(const W&T){string s;for(auto&x:T){s+=char('a'+x[0]);s+=char('0'+x[1]);}return s;}
W relabel(W T){map<int,int>M;for(auto&x:T){if(!M.count(x[0])){int s=M.size();M[x[0]]=s;}x[0]=M[x[0]];}return T;}

// Minimal repeated segment: a c1 ... c_{D-1} a, all c_i distinct with other visit outside the segment.
int main(int c,char**v){R=atoi(v[1]);MAXD=atoi(v[2]);int K=atoi(v[3]);
  set<W> cur;for(int a=0;a<3;a++){W T{{0,a},{0,(R-a+3)%3}};if(solv(T)<0)cur.insert(T);}
  for(int k=2;k<=K&&!cur.empty();k++){set<W> nx,core;
    for(auto T:cur){int last=k-2;int L=T[last][1];
      if(L==1&&k-1>=3)core.insert(T);
      W U=T;U[last][1]=1;U.insert(U.begin()+last+1,{k-1,(L+2)%3});int N=U.size();
      for(int g=last+2;g<N;g++)for(int a=0;a<3;a++){W X=U;int l=X[g][1];X[g][1]=a;X.insert(X.begin()+g+1,{k-1,(l-a+3)%3});if(solv(X)<0)nx.insert(X);}}
    printf("D=%d cores %zu:",k-1,core.size());int s=0;for(auto&T:core)if(s++<40)printf(" %s",show(T).c_str());
    printf("\n run of %d: unsolvable %zu:",k,nx.size());s=0;for(auto&T:nx)if(s++<40)printf(" %s",show(T).c_str());puts("");fflush(stdout);cur=nx;}
}
