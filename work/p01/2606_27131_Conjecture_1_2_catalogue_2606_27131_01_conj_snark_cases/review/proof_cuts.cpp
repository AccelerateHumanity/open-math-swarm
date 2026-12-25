// Unpruned Gray-code enumeration of ALL vertex subsets. stdin: n m, then m edges.
#include <cstdio>
#include <cstdint>
#include <map>
int main(){int n,m;scanf("%d %d",&n,&m);uint64_t N[64]={0};int d[64]={0};
for(int i=0;i<m;i++){int a,b;scanf("%d %d",&a,&b);N[a]|=1ull<<b;N[b]|=1ull<<a;d[a]++;d[b]++;}
uint64_t F=0;for(int v=0;v<n;v++)if(d[v]==2)F|=1ull<<v;
std::map<int,long>c2,c3,ca;long over=0;int best=-999;uint64_t S=0;int cut=0,e=0,s=0;
for(uint64_t k=0;;){ if(cut<=2)c2[s]++; if(cut<=3){ca[s]++;if(!(S&F))c3[s]++;}
 int o=e-3*(s/2);if(o>best)best=o;if(o>0)over++;
 if(++k>>n)break;int v=__builtin_ctzll(k);int t=__builtin_popcountll(N[v]&S);
 if(S>>v&1){cut-=d[v]-2*t;e-=t;s--;}else{cut+=d[v]-2*t;e+=t;s++;}S^=1ull<<v;}
printf("n=%d m=%d deg2=%d\n",n,m,__builtin_popcountll(F));
printf("cut<=2 sizes:");for(auto p:c2)printf(" %d:%ld",p.first,p.second);
printf("\ncut<=3 and no deg-2 vertex, sizes:");for(auto p:c3)printf(" %d:%ld",p.first,p.second);
printf("\ncut<=3 sizes:");for(auto p:ca)printf(" %d:%ld",p.first,p.second);
printf("\noverfull induced subgraphs: %ld, max of e-3[s/2] = %d\n",over,best);}
