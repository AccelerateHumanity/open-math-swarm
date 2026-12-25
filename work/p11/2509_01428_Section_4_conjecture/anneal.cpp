// WLOG G=H odd (all degrees odd). Search (H,l) minimising h_l(H); target h_l<n/2.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; int n; u A[24];
pair<int,long> ev(u l){ u x=0,p=0; int best=0; long c=1; for(u i=1;i<(1u<<n);i++){int b=__builtin_ctz(i); x^=1u<<b; p^=A[b]; if(!((p^l)&x)){int k=__builtin_popcount(x); if(k>best){best=k;c=1;} else if(k==best)c++;}} return {best,c};}
int main(int a,char**v){ n=atoi(v[1]); double T=atof(v[2]); mt19937 r(atoi(v[3])); auto t0=time(0); map<int,long> hist; long runs=0,ev_n=0; set<string> seen;
 while(time(0)-t0<T){ // random odd graph
  double pr=(r()%9+1)/10.0; for(int i=0;i<n;i++)A[i]=0; auto tog=[&](int i,int j){A[i]^=1u<<j;A[j]^=1u<<i;};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(r()/4294967296.0<pr)tog(i,j);
  vector<int> e; for(int i=0;i<n;i++)if(!(__builtin_popcount(A[i])&1))e.push_back(i); shuffle(e.begin(),e.end(),r); for(size_t i=0;i+1<e.size();i+=2)tog(e[i],e[i+1]);
  u l=r()&((1u<<n)-1); auto cur=ev(l); auto sc=[&](pair<int,long>p){return p.first*3.0+log((double)p.second);}; double s=sc(cur); int mn=cur.first; int steps=1500;
  for(int t=0;t<steps&&time(0)-t0<T;t++){ double tmp=1.5*(1-t/(double)steps)+0.05; u B[24]; memcpy(B,A,sizeof A); u l2=l; int m=r()%4;
   if(m==0)l2^=1u<<(r()%n); else {int k=3+r()%3; vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),r);for(int i=0;i<k;i++)tog(p[i],p[(i+1)%k]); if(m==3)l2^=1u<<p[0];}
   auto c=ev(l2); ev_n++; double s2=sc(c); if(s2<=s||exp((s-s2)/tmp)>r()/4294967296.0){s=s2;l=l2;cur=c;mn=min(mn,c.first);if(c.first<n/2){printf("COUNTEREXAMPLE n=%d l=%u h=%d A:",n,l,c.first);for(int i=0;i<n;i++)printf(" %u",A[i]);puts("");fflush(stdout);return 0;}} else memcpy(A,B,sizeof A);
  }
  hist[mn]++;runs++;}
 printf("n=%d runs=%ld evals=%ld min-h histogram:",n,runs,ev_n);for(auto&p:hist)printf(" %d:%ld",p.first,p.second);puts("");}
