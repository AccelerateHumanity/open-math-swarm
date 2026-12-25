#include <bits/stdc++.h>
using namespace std;
int p,r,q,N,M; // q=p^2, N=p^r points, M=q^r group size
vector<int> T; vector<int> cntd;
mt19937_64 rng(12345);
int enc(const vector<int>&v){int c=0;for(int i=r-1;i>=0;i--)c=c*q+v[i];return c;}
vector<int> elem; // T elements coords
int diffidx(int a,int b){ // a-b
  int c=0,m=1; for(int i=0;i<r;i++){int x=(a/m)%q, y=(b/m)%q; c+=((x-y+q)%q)*m; m*=q;} return c;}
int main(int argc,char**argv){
  p=atoi(argv[1]); r=atoi(argv[2]); int iters=atoi(argv[3]); rng.seed(atoi(argv[4]));
  q=p*p; N=1; M=1; for(int i=0;i<r;i++){N*=p;M*=q;}
  // precompute difference table via coordinates
  vector<vector<int>> base(N, vector<int>(r));
  for(int x=0;x<N;x++){int t=x; for(int i=0;i<r;i++){base[x][i]=t%p;t/=p;}}
  vector<int> f(N*r,0);
  auto elt=[&](int x){vector<int> v(r); for(int i=0;i<r;i++) v[i]=base[x][i]+p*f[x*r+i]; return enc(v);};
  vector<int> E(N); for(int x=0;x<N;x++)E[x]=elt(x);
  vector<int> cnt(M,0); int D=0;
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){int d=diffidx(E[a],E[b]); if(cnt[d]++==0)D++;}
  int best=D; double Tm=2.0;
  for(int it=0;it<iters;it++){
    Tm = 3.0*(1.0-(double)it/iters)+0.05;
    int x=rng()%N; int i=rng()%r; int old=f[x*r+i]; int nv=rng()%p; if(nv==old)continue;
    int oldE=E[x];
    // remove x
    int nD=D;
    for(int b=0;b<N;b++){ if(b==x){ continue;} int d1=diffidx(oldE,E[b]); if(--cnt[d1]==0)nD--; int d2=diffidx(E[b],oldE); if(--cnt[d2]==0)nD--; }
    f[x*r+i]=nv; int newE=elt(x); E[x]=newE;
    for(int b=0;b<N;b++){ if(b==x)continue; int d1=diffidx(newE,E[b]); if(cnt[d1]++==0)nD++; int d2=diffidx(E[b],newE); if(cnt[d2]++==0)nD++; }
    if(nD<=D || exp((D-nD)/Tm) > (rng()%1000000)/1e6){ D=nD; if(D<best){best=D;} }
    else { // revert
      for(int b=0;b<N;b++){ if(b==x)continue; int d1=diffidx(newE,E[b]); if(--cnt[d1]==0)nD--; int d2=diffidx(E[b],newE); if(--cnt[d2]==0)nD--; }
      f[x*r+i]=old; E[x]=oldE;
      for(int b=0;b<N;b++){ if(b==x)continue; int d1=diffidx(oldE,E[b]); if(cnt[d1]++==0)nD++; int d2=diffidx(E[b],oldE); if(cnt[d2]++==0)nD++; }
    }
  }
  int box=1; for(int i=0;i<r;i++) box*=(2*p-1);
  printf("p=%d r=%d best=%d box=%d final=%d\n",p,r,best,box,D);
}
