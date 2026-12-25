// all unique-union bases of binary matroids of corank g, as spanning E in F2^g\0, grown from bases (closed under contraction); tests Q7.7 (and counts Q7.6 failures)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long W;
int g,N; W D[64],O[64];
int main(int c,char**v){g=atoi(v[1]);double T=atof(v[2]);N=1<<g;
 for(int S=1;S<N;S++){D[S]=O[S]=0;for(int e=1;e<N;e++){int w=__builtin_popcount(e&S);if(w&1)D[S]|=1ull<<(e-1);if(w==1)O[S]|=1ull<<(e-1);}}
 vector<vector<int>>P;vector<int>p(g);iota(p.begin(),p.end(),0);do{vector<int>q(N);for(int e=1;e<N;e++)for(int i=0;i<g;i++)if(e>>i&1)q[e]|=1<<p[i];P.push_back(q);}while(next_permutation(p.begin(),p.end()));
 auto can=[&](W E){W b=~0ull;for(auto&q:P){W x=0;for(W t=E;t;t&=t-1)x|=1ull<<(q[__builtin_ctzll(t)+1]-1);b=min(b,x);}return b;};
 auto mins=[&](W E,vector<char>&mn){W d[64];for(int S=1;S<N;S++){d[S]=D[S]&E;if(!d[S])return false;}for(int S=1;S<N;S++){mn[S]=1;for(int t=1;t<N;t++)if(t!=S&&!(d[t]&~d[S])&&d[t]!=d[S]){mn[S]=0;break;}}return true;};
 vector<char>mn(N);auto uu=[&](W E){if(!mins(E,mn))return false;for(int S=1;S<N;S++)if(mn[S]&&(D[S]&~O[S]&E))return false;return true;};
 set<W>cur;function<void(W,int,int)>f=[&](W E,int st,int k){if(k==g){if(uu(E))cur.insert(can(E));return;}for(int e=st;e<N;e++)f(E|1ull<<(e-1),e+1,k+1);};f(0,1,0);
 long tot=0,bad=0,badconn=0,n76=0;auto t0=clock();
 for(int sz=g;!cur.empty();sz++){long b0=bad;set<W>nx;for(W E:cur){tot++;mins(E,mn);
   bool cs=true;for(int S=1;S<N&&cs;S++){bool dep=false;for(int t=1;t<N&&!dep;t++)if(!((D[t]&E)&~O[S]))dep=true;cs=dep;}
   W comp=0;for(int S=1;S<N;S++)if(mn[S]){comp=D[S]&E;break;}for(bool ch=true;ch;){ch=false;for(int S=1;S<N;S++)if(mn[S]){W d=D[S]&E;if((d&comp)&&(d&~comp)){comp|=d;ch=true;}}}bool conn=comp==E;
   if(!cs){bad++;if(conn&&!badconn++){printf("Q7.7 NO connected: ");for(int e=1;e<N;e++)if(E>>(e-1)&1)printf("%d ",e);puts("");}}
   if(cs&&conn){set<W>s;for(int S=0;S<N;S++)if(!s.insert(S?O[S]&E:0).second){n76++;break;}}
   for(int e=1;e<N;e++)if(!(E>>(e-1)&1)&&uu(E|1ull<<(e-1)))nx.insert(can(E|1ull<<(e-1)));
   if((clock()-t0)/double(CLOCKS_PER_SEC)>T){printf("TIME ");goto end;}}
  printf("size %d: %zu classes, non-cs %ld\n",sz,cur.size(),bad-b0);fflush(stdout);cur.swap(nx);}
 end:printf("g=%d classes %ld, not cycle system %ld (connected %ld), connected cs with noninjective unique union %ld\n",g,tot,bad,badconn,n76);}
