#include "b.h"
// Hypothesis: a signed antiperiodic tour minimising the (weighted) number of nonzeros of L gives L TU.
// B given as k columns-> we take r coordinates = rows of B, k columns with random weights.
int main(int c,char**v){int k=atoi(v[1]),R=atoi(v[2]),trials=atoi(v[3]);mt19937 g(1);
 // coordinates k, vectors list; enumerate all members with vectors as masks
 vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  long tot=0,badall=0,badone=0;Mat ex;
  for(auto&B:nx)for(int t=0;t<trials;t++){vector<int> w(r);for(auto&x:w)x=t?1+g()%(t%2?3:1000):1;
    vector<vector<array<int,2>>> d(k,vector<array<int,2>>(k));for(int i=0;i<k;i++)for(int j=0;j<k;j++){d[i][j]={0,0};for(int a=0;a<r;a++)d[i][j][(B[a]>>i^B[a]>>j)&1^1]+=w[a];} // d[..][0]: same sign: differing entries
    // enumerate tours
    Mat T(k,0);for(int a=0;a<r;a++)for(int i=0;i<k;i++)if(B[a]>>i&1)T[i]|=1<<a;
    vector<int> p(k);iota(p.begin(),p.end(),0);int best=1e9;vector<pair<vector<int>,vector<int>>> S;
    do{if(k>2&&p[1]>p[k-1])continue;for(int e=0;e<(1<<(k-1));e++){int s=0,prev=0;for(int i=1;i<k&&s<=best;i++){int x=e>>(i-1)&1;s+=d[p[i-1]][p[i]][prev^x];prev=x;}s+=d[p[k-1]][p[0]][prev^1];
       if(s<best){best=s;S.clear();}if(s==best){vector<int> sg(k,1);for(int i=1;i<k;i++)if(e>>(i-1)&1)sg[i]=-1;S.push_back({p,sg});}}}while(next_permutation(p.begin()+1,p.end()));
    int ok=0;for(auto&s:S)ok+=check(T,r,s.first,s.second);tot++;if(ok<(int)S.size()){badall++;ex=B;}if(!ok)badone++;}
  printf("k=%d r=%d classes %zu tests %ld  some min tour not TU %ld  no min tour TU %ld",k,r,nx.size(),tot,badall,badone);if(badall){printf(" ex");for(int b:ex)printf(" %d",b);}puts("");fflush(stdout);cur=nx;}}
