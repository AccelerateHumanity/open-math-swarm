#include <bits/stdc++.h>
using namespace std; typedef uint32_t u;
int main(int ac,char**av){int n=atoi(av[1]),c0=atoi(av[2]),pr=ac>3;int S=n*(n+1)/2;size_t N=1u<<n;
 vector<size_t> off(N+1);vector<int> sm(N,0);for(size_t m=1;m<N;m++)sm[m]=sm[m&(m-1)]+__builtin_ctz(m)+1;
 for(size_t m=0;m<N;m++)off[m+1]=off[m]+(S-sm[m])/2+1;vector<u> W(off[N]);
 auto g=[&](u m,int d){return W[off[m]+abs(d)/2];};
 for(size_t m=0;m<N;m++){int U=S-sm[m],p=U&1;for(int i=0;2*i+p<=U;i++){int d=2*i+p;if(!m){W[off[m]+i]=d;continue;}
   u a=0,b=0;for(u t=m;t;t&=t-1){int c=__builtin_ctz(t)+1;a=max(a,g(m^(1u<<(c-1)),d+c));b=max(b,g(m^(1u<<(c-1)),d-c));}W[off[m]+i]=a+b;}}
 // forward: tie-break prefers fewest runs, count prob mass
 map<pair<u,int>,double> cur,nx;cur[{(N-1)^(1u<<(c0-1)),c0}]=1;
 auto runs=[](u m){return __builtin_popcount(m&~(m<<1));};
 size_t totS=0;map<int,double> rh;
 for(int r=n-1;r>=1;r--){nx.clear();set<u> ss;for(auto&[k,pb]:cur){auto[m,d]=k;ss.insert(m);
   for(int s=0;s<2;s++){int e=s?-1:1;u best=0;vector<int> o;for(u t=m;t;t&=t-1){int c=__builtin_ctz(t)+1;u v=g(m^(1u<<(c-1)),d+e*c);if(v>best){best=v;o.clear();}if(v==best)o.push_back(c);}
     int bc=o[0];for(int c:o)if(runs(m^(1u<<(c-1)))<runs(m^(1u<<(bc-1))))bc=c;
     nx[{m^(1u<<(bc-1)),abs(d+e*bc)}]+=pb/2;
     if(pr&&r>=n-6){for(int i=0;i<n;i++)putchar(m>>i&1?'o':'.');printf(" d=%d %c ->",d,s?'-':'+');for(int c:o)printf(" %d",c);puts("");}}}
   totS+=ss.size();double mr[12]={0};for(auto&[k,pb]:cur)mr[runs(k.first)]+=pb;
   printf("r=%d states=%zu sets=%zu runs:",r,cur.size(),ss.size());for(int i=0;i<8;i++)printf(" %.4f",mr[i]);puts("");swap(cur,nx);}
 printf("total sets %zu\n",totS);}
