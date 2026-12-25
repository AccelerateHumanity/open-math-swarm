// reads graph6 (the complements F); prints any F whose complement is NOT Maxwell-sharp
#include "common.h"
int main(){mt19937_64 g(12345);map<pair<int,int>,vector<Tab>>T;string s;long N=0,bad=0;map<array<int,3>,long>cnt;
 while(getline(cin,s)){int n=s[0]-63;vector<pair<int,int>>E;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)E.push_back({i,j});
  int r=rmin(E.size());auto&v=T[{n,r}];while(v.size()<4)v.emplace_back(n,r,g);
  int best=0;for(auto&t:v){best=max(best,t.rank(E));if(best==(int)E.size())break;}
  N++;cnt[{n,(int)E.size(),r}]++;if(best<(int)E.size()){bad++;printf("BAD n=%d e=%d r=%d rank=%d %s\n",n,(int)E.size(),r,best,s.c_str());fflush(stdout);}}
 for(auto&c:cnt)printf("n=%d e=%d r=%d r(r+1)/2=%d graphs=%ld\n",c.first[0],c.first[1],c.first[2],c.first[2]*(c.first[2]+1)/2,c.second);
 printf("total %ld bad %ld\n",N,bad);}
