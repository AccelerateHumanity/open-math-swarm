#include "crimw.h"
// count Nerode classes of prefixes of length<=a w.r.t. suffixes of length<=b
int CK,LM;
int lab(u w,int mode){ w=trim(w); int g=T[w]; int n=len(w); if(g>3) g=3;
  if(mode==0) return g==0; if(mode==1) return n%2==0?(g==1):2; if(mode==2) return n%2?(g==2):2; if(mode==3) return n%2?2:g; 
  if(mode==4) return g; 
  if(mode==5){ if(n%2==0) return g; if(g==2) return 2; int k,L,R; score(w,k,L,R); if(k-L-R<=CK && L>=LM && R>=LM) return 9; return g; } return 0;}
int main(int c,char**v){int N=atoi(v[1]); int b=atoi(v[2]); CK=atoi(v[3]); LM=atoi(v[4]); build(N);
 for(int mode=0;mode<=5;mode++){ printf("mode%d:",mode); set<u> H; for(int a=0;a+b<=N;a++){ for(u p=(1ULL<<a);p<(2ULL<<a);p++){ u h=1469598103934665603ULL; for(int l=0;l<=b;l++) for(u s=0;s<(1ULL<<l);s++){ h^=lab((p<<l)|s,mode)+1; h*=1099511628211ULL; h^=h>>29;} H.insert(h);} printf(" %zu",H.size()); fflush(stdout);} puts(""); } }
