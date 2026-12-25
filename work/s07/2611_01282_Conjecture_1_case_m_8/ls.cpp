// Weighted local search for a distinct covering of Z/LZ using one class for every divisor d>=m of L.
// usage: ls L m seed seconds
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int L=atoi(argv[1]),m=atoi(argv[2]);unsigned seed=atoi(argv[3]);double T=atof(argv[4]);
  mt19937 rng(seed);
  vector<int> D; for(int d=m;d<=L;d++) if(L%d==0) D.push_back(d);
  int k=D.size(); vector<int> a(k); vector<int> c(L,0); vector<long long> w(L,1);
  // greedy initialisation in increasing order of modulus, ties and near-ties broken at random
  for(int i=0;i<k;i++){int d=D[i]; vector<int> g(d,0); for(int x=0;x<L;x++) if(!c[x]) g[x%d]++;
    int mx=*max_element(g.begin(),g.end()); int tol=max(1,L/(25*d)); vector<int> cand; for(int r=0;r<d;r++) if(g[r]>=mx-tol) cand.push_back(r);
    a[i]=cand[rng()%cand.size()]; for(int x=a[i];x<L;x+=d) c[x]++;}
  // uncovered set maintained
  vector<int> pos(L,-1), U; auto add=[&](int x){pos[x]=U.size();U.push_back(x);}; auto rem=[&](int x){int p=pos[x];int y=U.back();U[p]=y;pos[y]=p;U.pop_back();pos[x]=-1;};
  for(int x=0;x<L;x++) if(!c[x]) add(x);
  size_t best=U.size(); vector<int> tabu(k,0); long long it=0; auto t0=chrono::steady_clock::now();
  vector<int> besta=a;
  while(true){
    it++;
    if((it&1023)==0){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>T) break;}
    if(U.empty()) break;
    int x=U[rng()%U.size()];
    // candidate moves: for each modulus i, set a_i = x mod d_i. score = weight gained - weight lost
    long long bs=LLONG_MIN; int bi=-1, nb=0;
    for(int i=0;i<k;i++){ int d=D[i], na=x%d; if(na==a[i]) continue; if(tabu[i]>it) continue;
      long long s=0; for(int y=a[i];y<L;y+=d) if(c[y]==1) s-=w[y];
      for(int y=na;y<L;y+=d) if(c[y]==0) s+=w[y];
      if(s>bs){bs=s;bi=i;nb=1;} else if(s==bs){ if(rng()%(++nb)==0) bi=i; } }
    if(bi<0) continue;
    if(bs<=0){ // local min: bump weights of uncovered points
      for(int y:U) w[y]++;
      if(rng()%10) continue;
    }
    int d=D[bi]; for(int y=a[bi];y<L;y+=d){ if(--c[y]==0) add(y);} a[bi]=x%d; for(int y=a[bi];y<L;y+=d){ if(c[y]++==0) rem(y);} 
    tabu[bi]=it+3+rng()%5;
    if(U.size()<best){best=U.size();besta=a; fprintf(stderr,"it %lld best %zu\n",it,best);}
  }
  printf("L=%d m=%d seed=%u best=%zu iters=%lld\n",L,m,seed,best,it);
  if(best==0){ for(int i=0;i<k;i++) printf("%d %d\n",besta[i],D[i]); }
}
