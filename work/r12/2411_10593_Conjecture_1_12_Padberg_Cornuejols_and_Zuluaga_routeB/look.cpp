#include "b.h"
// column-maximal members: r rows, k=2(r-1) columns; show L with fewest nonzeros
int main(int c,char**v){int k=atoi(v[1]),R=2*(k-1);vector<Mat> cur={{0}};
 for(int r=2;r<=R&&cur.size();r++){std::set<vector<unsigned long>> seen;vector<Mat> nx;
  for(auto&B:cur){Minors m;m.init(k);int o[16];for(int b:B){srow(b,k,o);m.add(o,false);}
   for(int b=0;b<(1<<(k-1));b++){if(find(B.begin(),B.end(),b)!=B.end())continue;srow(b,k,o);if(!m.add(o,false))continue;m.pop();Mat N=B;N.push_back(b);if(seen.insert(canon(N,k)).second)nx.push_back(N);}}
  cur=nx;}
 Cyc C;for(auto&B:cur){Mat T(k,0);for(int i=0;i<R;i++)for(int j=0;j<k;j++)if(B[i]>>j&1)T[j]|=1<<i; // T: k rows, R cols
  long q=C.run(T,R,200000);int best=999;map<int,int> h;pair<vector<int>,vector<int>> bs;vector<int> cc;
  for(auto&s:C.sols){int z=0;for(int i=0;i<k;i++){int a=s.first[i],b=s.first[(i+1)%k],e=s.second[i]*(i+1<k?s.second[i+1]:-s.second[0]);int d=__builtin_popcount(T[a]^T[b]);z+=e>0?d:R-d;}h[z]++;if(z<best){best=z;bs=s;}}
  printf("sols %ld; nnz hist:",q);for(auto&p:h)printf(" %d:%d",p.first,p.second);puts("");
  for(int i=0;i<k;i++){int a=bs.first[i],b=bs.first[(i+1)%k],sb=i+1<k?bs.second[i+1]:-bs.second[0];for(int j=0;j<R;j++){int x=(bs.second[i]*((T[a]>>j&1)?-1:1)-sb*((T[b]>>j&1)?-1:1))/2;printf("%c","-.+"[x+1]);}puts("");}}
}
