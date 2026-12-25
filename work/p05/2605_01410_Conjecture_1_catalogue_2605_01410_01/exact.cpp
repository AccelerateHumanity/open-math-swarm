// Exact totals of bad / good / regular edges over ALL signatures (rotation system fixed;
// with argument "full" also over all rotation systems). Input lines: name n m a b a b ...
// Independent of any traversal bookkeeping: flags (edge,end,side); union by strands and corners.
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**){ bool full=c>1; string name;int n,m;
 while(cin>>name>>n>>m){ vector<int>a(2*m); for(auto&x:a)cin>>x;   // dart d=2e+end, vertex a[d]
  vector<vector<int>> inc(n); for(int d=0;d<2*m;d++)inc[a[d]].push_back(d);
  long long B=0,G=0,R=0,N=0; vector<long long> be(m,0);
  for(long P=0;P<(full?1L<<n:1);P++){
   vector<int> corner(4*m); // flag 2*dart+side ; side 1 = clockwise side, side 0 = other, relative to local orientation
   for(int v=0;v<n;v++)for(int k=0;k<3;k++){int d=inc[v][k],e=inc[v][(k+((P>>v&1)?2:1))%3]; corner[2*d+1]=2*e; corner[2*e]=2*d+1;}
   for(long L=0;L<(1L<<m);L++){ N++;
    vector<int> comp(4*m,-1),dir(4*m,0);int f=0;
    // walk: leave vertex at flag x, arrive at opposite dart; untwisted edge: side flips label (left stays left)
    for(int x0=0;x0<4*m;x0++)if(comp[x0]<0){int x=x0;do{comp[x]=f;dir[x]=0;int d=x>>1,s=x&1;int y=2*(d^1)+(s^1^(L>>(d>>1)&1));comp[y]=f;dir[y]=1;x=corner[y];}while(x!=x0);f++;}
    for(int e=0;e<m;e++){int x=4*e,y=4*e+1; if(comp[x]!=comp[y])R++; else if(dir[x]==dir[y])G++; else B++,be[e]++;}
   }}
  printf("%s n=%d m=%d N=%lld bad=%lld/%lld=%.6f m/3=%.4f m/4=%.4f diff(m/3-bad)=%.6f good==reg:%d perEdge:",name.c_str(),n,m,N,B,N,(double)B/N,m/3.,m/4.,m/3.-(double)B/N,G==R);
  for(auto x:be)printf(" %.4f",(double)x/N); puts("");}
}
