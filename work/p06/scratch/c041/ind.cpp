// maximise induced C_L in planar graphs on n vertices (triangulation flips + on/off edges, annealing)
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; mt19937_64 rg; int n,L; U A[40]; int nx_[40][40]; bool T[40][40];
long cnt;int s0,a0;
void ext(int u,int len,U in,U forb){ // in: path minus nothing; forb: vertices adjacent to interior or in path
  U c=A[u]&~forb&~((2u<<s0)-1);
  if(len==L-1){ c&=A[s0]&~((2u<<a0)-1); cnt+=__builtin_popcount(c); return;}
  c&=~A[s0];
  while(c){int w=__builtin_ctz(c);c&=c-1; ext(w,len+1,in,forb|A[u]|(1u<<w));}}
long count_(){cnt=0;for(s0=0;s0<n;s0++){U c=A[s0]&~((2u<<s0)-1);while(c){a0=__builtin_ctz(c);c&=c-1;
   ext(a0,2,0,(1u<<s0)|(1u<<a0));}}return cnt;}
long brute(){long t=0;vector<int>ix(n);for(U m=0;m<(1u<<n);m++)if(__builtin_popcount(m)==L){bool ok=1;for(int i=0;i<n&&ok;i++)if(m>>i&1)ok=__builtin_popcount(A[i]&m)==2;if(!ok)continue;U r=m&-m,p=0;while(r!=p){p=r;for(int i=0;i<n;i++)if(p>>i&1)r|=A[i]&m;}t+=r==m;}return t;}
int main(int c,char**v){n=atoi(v[1]);L=atoi(v[2]);double tl=atof(v[3]);rg.seed(atoi(v[4]));int k=(L-1)/2;long h=1;for(int i=0;i<k;i++)h*=(n-k-1+i)/k;
 auto t0=clock();long best=0;U B[40];auto R=[&](){return (rg()>>11)*0x1p-53;};
 while((clock()-t0)/1e6<tl){memset(T,0,sizeof T);memset(A,0,sizeof A);auto tri=[&](int a,int b,int d){nx_[a][b]=d;nx_[b][d]=a;nx_[d][a]=b;T[a][b]=T[b][a]=T[b][d]=T[d][b]=T[a][d]=T[d][a]=1;};
  tri(0,1,2);tri(1,0,2);vector<array<int,3>>f={{0,1,2},{1,0,2}};for(int x=3;x<n;x++){int i=rg()%f.size();auto q=f[i];f[i]={q[0],q[1],x};f.push_back({q[1],q[2],x});f.push_back({q[2],q[0],x});tri(q[0],q[1],x);tri(q[1],q[2],x);tri(q[2],q[0],x);}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(T[i][j]&&R()<.6){A[i]|=1u<<j;A[j]|=1u<<i;}
  long cur=count_();long N=400000;double sc=0;
  for(long it=0;it<N&&(clock()-t0)/1e6<tl;it++){U S[40];memcpy(S,A,sizeof A);struct F{int u,v,x,y;};vector<F>un;int mv=1+rg()%3;
   while(mv--){int a=rg()%n,b=rg()%n;if(a==b||!T[a][b])continue;if(rg()%2){A[a]^=1u<<b;A[b]^=1u<<a;}
     else{int x=nx_[a][b],y=nx_[b][a];if(x==y||T[x][y])continue;bool on=A[a]>>b&1;un.push_back({a,b,x,y});T[a][b]=T[b][a]=0;tri(x,a,y);tri(y,b,x);if(on){A[a]^=1u<<b;A[b]^=1u<<a;}if(rg()%3){A[x]|=1u<<y;A[y]|=1u<<x;}else{A[x]&=~(1u<<y);A[y]&=~(1u<<x);}}}
   long d=count_();double t=0.12*(max(cur,3L))*pow(1-(double)it/N,1.5)+1e-9;
   if(d>=cur||R()<exp((d-cur)/t)){cur=d;if(d>best){best=d;memcpy(B,A,sizeof A);}}
   else{memcpy(A,S,sizeof A);for(int i=un.size()-1;i>=0;i--){auto[u,w,x,y]=un[i];T[x][y]=T[y][x]=0;tri(u,w,x);tri(w,u,y);}}}}
 memcpy(A,B,sizeof A);printf("n=%d L=%d best=%ld h=%ld brute=%ld edges:",n,L,best,h,n<=20?brute():-1);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i]>>j&1)printf(" %d-%d",j,i);puts("");}
