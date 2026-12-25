// test 2|Z| >= |X|+|D|-|H(Z)|, X={x in Z: for all y in D, x+y in Z or x-y in Z}, D=-D contains 0, cyclic Z/e
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**v){int e=atoi(v[1]);u full=(1u<<e)-1;
 auto rot=[&](u Z,int k){k%=e;return k?((Z<<k)|(Z>>(e-k)))&full:Z;};
 int worst=99;long viol=0;map<int,long> hist;
 int h=e/2; 
 for(u Z=1;Z<=full;Z+=2){ int H=0;for(int k=0;k<e;k++)H+=rot(Z,k)==Z;
  vector<u> ok(h+1);for(int y=1;y<=h;y++)ok[y]=Z&(rot(Z,y)|rot(Z,e-y));
  int z=__builtin_popcount(Z);
  // gray over subsets of y in 1..h
  vector<u> X(1u<<h);X[0]=Z;vector<int>sz(1u<<h);sz[0]=1;
  for(u m=1;m<(1u<<h);m++){int b=__builtin_ctz(m);X[m]=X[m&(m-1)]&ok[b+1];sz[m]=sz[m&(m-1)]+((2*(b+1)==e)?1:2);
   if(!X[m])continue;int s=2*z-__builtin_popcount(X[m])-sz[m]+H;hist[s]++;
   if(s<0){viol++;if(viol<=4){printf("viol s=%d H=%d Z:",s,H);for(int i=0;i<e;i++)if(Z>>i&1)printf(" %d",i);printf(" X:");for(int i=0;i<e;i++)if(X[m]>>i&1)printf(" %d",i);printf(" D+:");for(int i=0;i<h;i++)if(m>>i&1)printf(" %d",i+1);puts("");}}}
 }
 printf("e=%d viol=%ld;",e,viol);int k=0;for(auto&p:hist)if(k++<4)printf(" %d:%ld",p.first,p.second);puts("");}
