// conj:sigma / conj:R hunt: generators m + offsets, offsets subset of [0,w]
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int m0=atoi(v[1]),m1=atoi(v[2]),w=atoi(v[3]),kmax=atoi(v[4]);
 int best=99; long cnt=0;double bR=9;
 vector<int> d,o;
 for(int m=m0;m<=m1;m++) for(int mask=1;mask<(1<<w);mask++){ int k=__builtin_popcount(mask); if(k>kmax||k<2) continue;
  vector<int> g; for(int i=0;i<w;i++) if(mask>>i&1) if(i+1<m) g.push_back(m+i+1);
  if((int)g.size()!=k) continue;
  // boolean sieve via apery relax (gens < 2m so all minimal)
  d.assign(m,1<<29); d[0]=0; int G=m; for(int x:g)G=__gcd(G,x); if(G>1)continue;
  for(int x:g){int s=x%m; int q=__gcd(s,m); for(int r=0;r<q;r++){int p=r,b=r; for(int i=0,z=r;i<m/q;i++){if(d[z]<d[b])b=z; z=(z+s)%m;} if(d[b]>=1<<29)continue; p=b; for(int i=0;i<m/q;i++){int z=(p+s)%m; d[z]=min(d[z],d[p]+x); p=z;}}}
  vector<int> pf; for(int r=0;r<m;r++){bool ok=1; for(int x:g) if(d[(r+x)%m]==d[r]+x){ok=0;break;} if(ok)pf.push_back(d[r]-m);}
  int e=k+1,t=pf.size(); if(t<e) continue; cnt++;
  sort(pf.begin(),pf.end()); vector<long> la; for(int f:pf){long s=0; for(int r=0;r<m;r++) if(d[r]<f) s+=(f-d[r])/m+1; la.push_back(s);}
  long n=la.back(),sig=0,L=0,gg=0; for(long l:la){sig+=n-l;L+=l;} for(int r=0;r<m;r++)gg+=d[r]/m;
  long sl=e-1+sig-t; long R=L-gg; for(int i=0;i<t+1-e;i++)R-=la[i];
  double rr=(double)R/n;
  if(sl<best||sl<0||(sl==0&&t>=e+3&&cnt%50==0)||R<0||rr<bR){ if(sl<best)best=sl; if(rr<bR)bR=rr; printf("m=%d e=%d t=%d n=%ld sig=%ld slack=%ld R=%ld F=%d g=%ld gens",m,e,t,n,sig,sl,R,pf.back(),gg); for(int x:g)printf(" %d",x-m); puts(""); fflush(stdout);} }
 printf("tested %ld with t>=e\n",cnt);}
