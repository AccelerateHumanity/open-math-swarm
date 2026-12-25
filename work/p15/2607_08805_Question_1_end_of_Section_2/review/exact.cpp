// Exact number U(n) of index unstable 3-subsets of Z_n: for each {0,p,q} enumerate maximal independent
// sets (containing 0, by translation) of the Cayley graph and stop once two sizes occur.
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
typedef unsigned long long u; int n; u N[64]; u sizes;
void bk(u P,u X,int k){ if(sizes&(sizes-1))return; if(!P&&!X){sizes|=1ull<<k;return;} if(!P)return;
 // complement-graph Bron-Kerbosch; pivot = vertex whose closed neighbourhood meets P least
 u C=P|X; int b=99;u best=0; for(u c=C;c;c&=c-1){int v=__builtin_ctzll(c);u m=P&(N[v]|1ull<<v);int t=__builtin_popcountll(m);if(t<b){b=t;best=m;}}
 for(u m=best;m;m&=m-1){int v=__builtin_ctzll(m);u cl=N[v]|1ull<<v;bk(P&~cl,X&~cl,k+1);P&=~(1ull<<v);X|=1ull<<v;}}
int main(int c,char**a){int lo=atoi(a[1]),hi=atoi(a[2]);for(n=lo;n<=hi;n++){long pairs=0,unitst=0;int phi=0;std::set<int> st;
 for(int i=1;i<n;i++)phi+=std::gcd(i,n)==1;
 u all=(1ull<<n)-1;
 for(int p=1;p<n;p++)for(int q=1;q<n;q++)if(p!=q){u D=0;for(int d:{p,n-p,q,n-q,(p-q+n)%n,(q-p+n)%n})D|=1ull<<d;
  for(int v=0;v<n;v++)N[v]=((D<<v)|(v?D>>(n-v):0))&all;
  sizes=0;bk(all&~D&~1ull,0,1);bool un=sizes&(sizes-1);pairs+=un;if(!un&&std::gcd(p,n)==1){unitst++;if(p==1)st.insert(q);}}
 printf("n=%d %s U=%ld bound=%g ok=%d stable unit pairs=%ld stable t:",n,phi==n-1?"prime":"comp",n*pairs/6,n*(double)phi*(n-2)/6,(int)(pairs>=(long)phi*(n-2)),unitst);for(int t:st)printf(" %d",t);puts("");fflush(stdout);}}
