#include "crimw.h"
// test: property (g restricted to {0,1,2,other}) depends only on run classes with cutoff c: r -> r if r<=c else c-1 or c by parity
static vector<int> runs(u w){ string s=str(w); vector<int>o; for(size_t i=0;i<s.size();){size_t j=i;while(j<s.size()&&s[j]==s[i])j++; o.push_back(j-i); i=j;} return o;}
int main(int c,char**v){int N=atoi(v[1]); build(N);
 for(int mode=1;mode<=3;mode++) for(int c=2;c<=7;c++){ map<int,long> bad; map<int,u> ex; for(int n=2;n<=N;n++) for(u m=0;m<(1ULL<<(n-2));m++){u w=(1ULL<<n)|(m<<1)|1; 
   auto r=runs(w); u x=1; bool ch=false; for(size_t i=0;i<r.size();i++){int t=r[i]; if(t>c){ch=true; t=c-((t-c)%2);} for(int j=0;j<t;j++) x=x<<1|(i&1);} if(!ch) continue;
   int a=T[w],b=T[x]; if(mode<3?((a==mode)!=(b==mode)):a!=b){ int k=r.size()/2; if(!bad[k]++) ex[k]=w; } }
  printf("mode %d c=%d:",mode,c); for(auto&p:bad) printf(" k%d:%ld(%s)",p.first,p.second,str(ex[p.first]).c_str()); puts(""); fflush(stdout);} }
