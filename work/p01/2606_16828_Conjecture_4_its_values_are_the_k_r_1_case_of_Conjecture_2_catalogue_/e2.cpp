#include "crimw.h"
// exceptions by runs count k and longest run
static string rl(u w){ string s=str(w),o; for(size_t i=0;i<s.size();){size_t j=i;while(j<s.size()&&s[j]==s[i])j++; o+=(s[i]=='0'?" ":".")+to_string(j-i); i=j;} return o;}
int main(int c,char**v){int N=atoi(v[1]); int P=atoi(v[2]); build(N);
 for(int n=N-3;n<=N;n++){ map<int,long> hk,hc; vector<u> ex; for(u m=0;m<(1ULL<<(n-2));m++){u w=(1ULL<<n)|(m<<1)|1; int g=T[w]; if(n%2? g==2 : (g!=0&&g!=2)){ int k,L,R; score(w,k,L,R); hk[k]++; 
   // core length: strip good pairs
   u x=w; string s=str(w); if(L+R>=k) hc[0]++; else { size_t p=0; for(int i=0;i<L;i++){p++; while(s[p]=='1')p++;} size_t q=s.size(); for(int i=0;i<R;i++){q--; while(s[q-1]=='0')q--;} hc[q-p]++; }
   ex.push_back(w);} }
  printf("n=%d #=%zu\n k:",n,ex.size()); for(auto&p:hk) printf(" %d:%ld",p.first,p.second); printf("\n core:"); for(auto&p:hc) printf(" %d:%ld",p.first,p.second); puts("");
  if(n>=N-1){ mt19937 r(1); shuffle(ex.begin(),ex.end(),r); for(int i=0;i<P&&i<(int)ex.size();i++) {int k,L,R; score(ex[i],k,L,R); printf("  g=%d L%d R%d k%d %s\n",T[ex[i]],L,R,k,rl(ex[i]).c_str());} } } }
