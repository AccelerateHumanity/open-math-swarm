// Search for blocks beating the Wang-Tian constant (2605.01269 Conj 1): digraph D on n vertices without k-strong subdigraph,
// S={0..k-2}; gluing copies along S gives slope (g(D)-g(D[S]))/(n-k+1), g=arcs-C(n,2). Conjecture needs slope<=(3k-4)/2.
#include <bits/stdc++.h>
using namespace std; int n,k; int o[12]; vector<char> c[8];
bool strong(int m){ int s=m&-m,r=s,f=s; while(f){int v=__builtin_ctz(f); f&=f-1; int t=o[v]&m&~r; r|=t; f|=t;} if(r!=m) return false;
 // reverse
 r=s; bool ch=true; while(ch&&r!=m){ ch=false; for(int x=m&~r;x;x&=x-1){int v=__builtin_ctz(x); if(o[v]&r){r|=1<<v; ch=true;}}} return r==m; }
bool bad(){ int N=1<<n; for(int m=1;m<N;m++){ c[0][m]=strong(m); for(int j=1;j<k;j++){ char q=c[j-1][m]; for(int x=m;q&&x;x&=x-1){int w=m&~(x&-x); if(w) q=c[j-1][w]; } c[j][m]=q; } if(c[k-1][m]&&__builtin_popcount(m)>=k+1) return true;} return false; }
int main(int a,char**v){ mt19937 R(atoi(v[4])); double T=atof(v[3]); 
 for(k=3;k<=atoi(v[1]);k++) for(n=k+1;n<=atoi(v[2]);n++){ for(auto&x:c) x.assign(1<<n,0); int s=k-1; double best=-1e9; int bo[12]; double bg=-1e9; auto t0=chrono::steady_clock::now(); long it=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ // restart
   vector<int> p(n); iota(p.begin(),p.end(),0); shuffle(p.begin(),p.end(),R); for(int i=0;i<n;i++){o[i]=0;} for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) o[p[i]]|=1<<p[j];
   double cur=0; auto val=[&](){int t=0,u=0; for(int i=0;i<n;i++){t+=__builtin_popcount(o[i]); if(i<s) u+=__builtin_popcount(o[i]&((1<<s)-1));} bg=max(bg,(double)t-n*(n-1)/2); return (double)(t-n*(n-1)/2-(u-s*(s-1)/2));};
   cur=val(); int IT=6000; for(int z=0;z<IT;z++){ it++; double temp=0.9*(1-(double)z/IT)+0.05; int sv[12]; memcpy(sv,o,sizeof sv); int i=R()%n,j=R()%n; if(i==j) continue; o[i]^=1<<j; if(R()%2){ int x=R()%n,y=R()%n; if(x!=y) o[x]^=1<<y; }
     double nw=0; { nw=0; int t=0,u=0; for(int q=0;q<n;q++){t+=__builtin_popcount(o[q]); if(q<s) u+=__builtin_popcount(o[q]&((1<<s)-1));} nw=t-n*(n-1)/2-(u-s*(s-1)/2); }
     if(nw<cur && exp((nw-cur)/temp)*4294967296.0<R()){memcpy(o,sv,sizeof sv);continue;}
     if(bad()){memcpy(o,sv,sizeof sv);continue;} cur=nw; val(); if(cur>best){best=cur;memcpy(bo,o,sizeof bo);} } }
  printf("k=%d n=%d best block gain %.0f  slope %.3f vs conj %.3f | max g %.0f (formula %.1f) %s\n",k,n,best,best/(n-s),(3*k-4)/2.0,bg,1.5*(k-4/3.)*(n-k+1),best/(n-s)>(3*k-4)/2.0+1e-9?"BEATS":""); 
  if(best/(n-s)>(3*k-4)/2.0+1e-9){for(int i=0;i<n;i++) printf("%d ",bo[i]); puts("");} fflush(stdout);} }
