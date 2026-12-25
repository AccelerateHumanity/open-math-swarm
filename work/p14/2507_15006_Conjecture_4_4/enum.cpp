// Enumerate all numerical semigroups up to genus G; for each genus the distribution of the type over leaves.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef unsigned __int128 B; const B one=1;
int G; long long n[64], lf[64][64]; vector<B> ex[64];
void rec(B L,int m,int F,int g){ // L: bits 0..127 (all bits >F set)
  n[g]++;
  B nz=L&~one, sums=0;
  for(int a=m;2*a<=F+m;a++) if(nz>>a&1) sums|=nz<<a;
  bool leaf=true;
  for(int x=F+1;x<=F+m;x++) if((nz>>x&1)&&!(sums>>x&1)){ leaf=false;
    if(g<G) rec(L&~(one<<x), x==m?m+1:m, x, g+1); }
  if(leaf){ int t=0; for(int x=1;x<=F;x++) if(!(L>>x&1) && !((nz<<x)&~L)) t++;
    lf[g][t]++; int q=g/4,r=g%4,b=r<2?2*q-1:(r==2?2*q:2*q+1); if(t>b&&g>=2) ex[g].push_back(L);} }
int main(int c,char**v){ G=atoi(v[1]); rec(~(B)0 & ~(one<<1),2,1,1);
  for(int g=1;g<=G;g++){ int q=g/4,r=g%4,b=r<2?2*q-1:(r==2?2*q:2*q+1),mx=0; for(int t=0;t<64;t++) if(lf[g][t]) mx=t;
    printf("g=%d n=%lld maxtype=%d count=%lld bound=%d%s\n",g,n[g],mx,lf[g][mx],b,(g>=2&&mx>b)?" VIOLATED":"");
    for(B L:ex[g]){ printf("  gaps:"); for(int x=1;x<100;x++) if(!(L>>x&1)) printf(" %d",x); puts(""); } } }
