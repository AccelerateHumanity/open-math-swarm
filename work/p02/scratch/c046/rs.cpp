#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
int p; u FULL;
inline u rot(u A,int b){ if(b==0)return A; return ((A<<b)|(A>>(p-b)))&FULL;}
int main(int argc,char**argv){
  p=atoi(argv[1]); int lmax=atoi(argv[2]); FULL=(1ULL<<p)-1;
  vector<vector<u>> bypc(p+1);
  for(u A=0;A<=FULL;A++) bypc[__builtin_popcountll(A)].push_back(A);
  long long crit=0,bad=0;
  map<tuple<int,int,int>,long long> stats;
  for(int l=3;l<=lmax;l++){
    // B contains 0,1
    vector<u> Bs; for(u B: bypc[l]) if((B&3)==3) Bs.push_back(B);
    for(int k=l+3;k+l<=p;k++){
      for(u B:Bs){ int bl[64],nb=0; for(u T=B;T;T&=T-1) bl[nb++]=__builtin_ctzll(T);
        for(u A: bypc[k]){
          u R=0; for(int i=0;i<nb;i++) R|=rot(A&~(1ULL<<bl[i]),bl[i]);
          if(__builtin_popcountll(R)!=k+l-2) continue;
          crit++;
          u S=0; for(int i=0;i<nb;i++) S|=rot(A,bl[i]);
          int s=__builtin_popcountll(S);
          stats[{k,l,s}]++;
          if(s!=k+l-1 && s!=p){ bad++; if(bad<=20){printf("COUNTER p=%d k=%d l=%d |A+B|=%d A=",p,k,l,s); for(int i=0;i<p;i++) if(A>>i&1)printf("%d,",i); printf(" B="); for(int i=0;i<nb;i++)printf("%d,",bl[i]); printf(" k+2l=%d\n",k+2*l);} }
        }
      }
    }
  }
  printf("p=%d crit=%lld bad=%lld\n",p,crit,bad);
  for(auto&e:stats){auto [k,l,s]=e.first; if(s!=k+l-1) printf(" k=%d l=%d |A+B|=%d count=%lld\n",k,l,s,e.second);}
}
