#include "crimw.h"
static vector<int> runs(u w){ string s=str(w); vector<int>o; for(size_t i=0;i<s.size();){size_t j=i;while(j<s.size()&&s[j]==s[i])j++; o.push_back(j-i); i=j;} return o;}
int main(int c,char**v){int N=atoi(v[1]); build(N); // X_even families: classes 1, o(>=3), e
 map<int,map<string,int>> F; for(int n=2;n<=N;n+=2) for(u m=0;m<(1ULL<<(n-2));m++){u w=(1ULL<<n)|(m<<1)|1; if(T[w]!=1) continue; auto r=runs(w); string s; for(size_t i=0;i<r.size();i++){ if(i%2==0&&i) s+=' '; s+= r[i]==1?'1':r[i]%2?'o':'e';} F[r.size()/2][s]++; }
 for(auto&p:F){printf("k=%d: %zu classes\n",p.first,p.second.size()); for(auto&q:p.second) printf("  %s : %d\n",q.first.c_str(),q.second);} }
