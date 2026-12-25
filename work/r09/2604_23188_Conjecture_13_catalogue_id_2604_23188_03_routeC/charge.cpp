// Charge every position x to the vector of the longest abelian square starting (mode 0) / centred (mode 1) at x.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <algorithm>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),mode=atoi(v[2]);int best=0,bl=0;map<int,long long>hm,hl;
 for(long x=0;x<(1L<<(n-1));x++){int f[64]={0};for(int i=0;i<n;i++)f[i+1]=f[i]+((x>>i)&1);
  map<pair<int,int>,int>C;int lost=0;
  for(int s=0;s<=n;s++){int g=0;if(mode==0){for(int m=(n-s)/2;m>=1&&!g;m--)if(f[s]+f[s+2*m]==2*f[s+m])g=m;if(g)C[{g,f[s+g]-f[s]}]++;}
   else{for(int m=min(s,n-s);m>=1&&!g;m--)if(f[s-m]+f[s+m]==2*f[s])g=m;if(g)C[{g,f[s]-f[s-g]}]++;}
   if(!g)lost++;}
  int M=0;for(auto&t:C)M=max(M,t.second);hm[M]++;hl[lost]++;
  if(M>best||lost>bl){best=max(M,best);bl=max(bl,lost);for(int i=0;i<n;i++)putchar('a'+((x>>i)&1));printf(" mult %d lost %d\n",M,lost);}
 }
 printf("n=%d mode=%d mult:",n,mode);for(auto&t:hm)printf(" %d:%lld",t.first,t.second);printf(" lost:");for(auto&t:hl)printf(" %d:%lld",t.first,t.second);puts("");}
