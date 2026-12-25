// Simulated annealing over bipartite graphs with k left vertices, n right vertices and arbitrary q-covers, profile a=1.
// maximises log Z_H/Z_G over nonflat covers. usage: sa k q n seconds seed mode
#include <bits/stdc++.h>
using namespace std; typedef double D; 
int k,q,n,N; mt19937_64 rg; vector<vector<int>> P; vector<vector<int>> X;
struct R{int mask; int s[8];};
void wt(const R&r,vector<D>&w,bool triv){ for(int x=0;x<N;x++){int c=0;for(int u=0;u<k;u++)if(r.mask>>u&1)c|=1<<(triv?X[x][u]:P[r.s[u]][X[x][u]]); w[x]=q-__builtin_popcount(c);} }
int fnd(vector<int>&p,int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}
bool flat(const vector<R>&g){ // cover comps == q * base comps
 vector<int>p((k+n)*q),b(k+n);iota(p.begin(),p.end(),0);iota(b.begin(),b.end(),0);int cp=p.size(),cb=b.size();
 for(int j=0;j<n;j++)for(int u=0;u<k;u++)if(g[j].mask>>u&1){int a=fnd(b,u),c=fnd(b,k+j);if(a!=c)b[a]=c,cb--;
  for(int i=0;i<q;i++){int a=fnd(p,u*q+i),c=fnd(p,(k+j)*q+P[g[j].s[u]][i]);if(a!=c)p[a]=c,cp--;}}
 return cp==q*cb;}
int main(int c,char**v){k=atoi(v[1]);q=atoi(v[2]);n=atoi(v[3]);D secs=atof(v[4]);rg.seed(atoi(v[5]));int mode=atoi(v[6]);
 vector<int>p(q);iota(p.begin(),p.end(),0);do P.push_back(p);while(next_permutation(p.begin(),p.end()));
 N=1;for(int i=0;i<k;i++)N*=q;X.assign(N,vector<int>(k));for(int x=0;x<N;x++){int y=x;for(int u=0;u<k;u++)X[x][u]=y%q,y/=q;}
 auto U=[&]{return uniform_real_distribution<D>(0,1)(rg);};
 auto t0=chrono::steady_clock::now();D best=-1e9;long it=0,runs=0;
 while(chrono::duration<D>(chrono::steady_clock::now()-t0).count()<secs){runs++;
  vector<R>g(n);for(auto&r:g){do r.mask=rg()%(1<<k);while(__builtin_popcount(r.mask)<2);for(int u=0;u<k;u++)r.s[u]=U()<.5?0:rg()%P.size();}
  vector<vector<D>>H(n,vector<D>(N)),G=H;for(int j=0;j<n;j++)wt(g[j],H[j],0),wt(g[j],G[j],1);
  auto ev=[&](){static vector<D>a,b;a.assign(N,1);b.assign(N,1);for(int j=0;j<n;j++)for(int x=0;x<N;x++)a[x]*=H[j][x],b[x]*=G[j][x];
   D zh=0,zg=0;for(int x=0;x<N;x++)zh+=a[x],zg+=b[x];if(zg==0)return -50.;if(zh>zg+.5&&zg<1e14){printf("VIOLATION %.0f %.0f\n",zh,zg);for(auto&r:g){printf("mask %d:",r.mask);for(int u=0;u<k;u++)printf(" %d",r.s[u]);puts("");}fflush(stdout);exit(0);}
   if(zh==0)return -40.;return mode?-log(1+zg-zh):log(zh/zg);};
  D cur=ev();int S=4000;for(int s=0;s<S;s++,it++){D T=.5*pow(.01,(D)s/S);int j=rg()%n;R o=g[j];auto oh=H[j],og=G[j];
   if(U()<.35){do g[j].mask^=1<<(rg()%k);while(__builtin_popcount(g[j].mask)<2);}else g[j].s[rg()%k]=rg()%P.size();
   wt(g[j],H[j],0);wt(g[j],G[j],1);D e=ev();
   if((e>=cur||U()<exp((e-cur)/T))&&!flat(g)){cur=e;if(e>best){best=e;}}
   else g[j]=o,H[j]=oh,G[j]=og;}
 }
 printf("k%d q%d n%d mode%d iters %ld runs %ld best %.6g\n",k,q,n,mode,it,runs,best);}
