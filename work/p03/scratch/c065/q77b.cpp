// E subset of F2^g\0 (coordinates = membership of element in basis cycles). Q7.6, Q7.7 of 2609.13361.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; typedef uint64_t W;
int g,N; W D[64],O[64]; // masks over nonzero vectors e (bit e-1)
int main(int c,char**v){ g=atoi(v[1]); double T=atof(v[2]); N=1<<g; mt19937 R(1);
 for(int S=1;S<N;S++){D[S]=O[S]=0;for(int e=1;e<N;e++){int w=__builtin_popcount(e&S);if(w&1)D[S]|=1ull<<(e-1);if(w==1)O[S]|=1ull<<(e-1);}}
 long n76=0,n77=0,cnt77=0,cnt76=0,tot=0; auto t0=clock();
 W full=(N-1==31)?0:((1ull<<(N-1))-1); 
 auto proc=[&](W E){ tot++; W d[64]; bool mn[64]; for(int S=1;S<N;S++){d[S]=D[S]&E;if(!d[S])return;} // spanning
  for(int S=1;S<N;S++){mn[S]=true;for(int t=1;t<N;t++)if(t!=S&&(d[t]&~d[S])==0&&d[t]!=d[S]){mn[S]=false;break;}}
  // connected: circuits' hypergraph
  W comp=0; {int s0=0;for(int S=1;S<N;S++)if(mn[S]){comp=d[S];break;} bool ch=true;while(ch){ch=false;for(int S=1;S<N;S++)if(mn[S]&&(d[S]&comp)&&(d[S]&~comp)){comp|=d[S];ch=true;}}} if(comp!=E)return;
  bool uu=true; for(int S=1;S<N&&uu;S++)if(mn[S]&&((D[S]&~O[S])&E))uu=false;
  bool cs=true; for(int S=1;S<N&&cs;S++){bool dep=false;for(int t=1;t<N&&!dep;t++)if((d[t]&~O[S])==0)dep=true;cs=dep;}
  if(uu){cnt77++; if(!cs){if(!n77++){printf("Q7.7 NO: E=");for(int e=1;e<N;e++)if(E>>(e-1)&1)printf("%d ",e);puts("");}}}
  bool circ=true;for(int i=0;i<g;i++)circ&=mn[1<<i];
  if(cs&&circ){cnt76++; set<W>s;bool inj=true;for(int S=1;S<N;S++)if(!s.insert(O[S]&E).second)inj=false; if(!inj){if(!n76++){printf("Q7.6 NO: E=");for(int e=1;e<N;e++)if(E>>(e-1)&1)printf("%d ",e);puts("");}}}
 };
 if(g<=4){for(W E=1;E<=full;E++)proc(E);} else while((clock()-t0)/double(CLOCKS_PER_SEC)<T){W E=0;int m=g+R()%6;while(__builtin_popcountll(E)<m)E|=1ull<<(R()%63);proc(E);}
 printf("g=%d sets %ld; unique-union bases %ld non-cycle-system %ld; circuit systems %ld noninjective %ld\n",g,tot,cnt77,n77,cnt76,n76);
}
