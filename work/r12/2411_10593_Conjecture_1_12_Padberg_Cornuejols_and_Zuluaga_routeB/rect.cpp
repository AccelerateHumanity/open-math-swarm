#include "b.h"
// enumerate all r x k members with pairwise nonparallel rows; test cyclic order
int main(int c,char**v){int k=atoi(v[1]),R=atoi(v[2]);vector<Mat> cur={{0}};Cyc C;
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  long bad=0,mn=1e9;for(auto&B:nx){long q=C.run(B,k,c>3?atol(v[3]):1);mn=min(mn,q);if(!q){if(bad++<3){printf("BAD:");for(int b:B)printf(" %d",b);puts("");}}}
  printf("k=%d r=%d classes %zu bad %ld min %ld\n",k,r,nx.size(),bad,mn);fflush(stdout);cur=nx;}}
