// read bipartite graphs (T = vertices 0..k, S = k+1..2k); replace one T-vertex by an adjacent pair d1 d2; print exact minor-minimal ones
#include "g.h"
int main(){string s;long t=0,c=0,mn=0;unordered_set<string> seen;while(getline(cin,s)){if(s.empty()||s[0]=='>')continue;G b=parse(s);int k=b.n/2;
 bool ok=true;int low=0;for(int x=k+1;x<b.n;x++)if(__builtin_popcount(b.a[x])<4)low++;
 if(ok)for(int d=0;d<=k;d++){bool o=true;for(int x=k+1;x<b.n;x++)if(__builtin_popcount(b.a[x])<4&&!b.has(x,d))o=false;if(!o)continue;vector<int>N;for(int x=k+1;x<b.n;x++)if(b.has(d,x))N.push_back(x);int q=N.size(),p3=1;for(int i=0;i<q;i++)p3*=3;
  for(int code=0;code<p3;code++){G g=b;g.n=b.n+1;g.a[b.n]=0;int e=b.n,A=0,B=0,cc=code;for(int i=0;i<q;i++){int z=cc%3;cc/=3;if(z!=1)A++;if(z!=0)B++;if(z==1)g.del(d,N[i]);if(z!=0)g.add(e,N[i]);}if(A<3||B<3)continue;if(A<B)continue;g.add(d,e);if(!mindeg4(g))continue;
   t++;if(!conn4(g)||ham(g))continue;c++;G o2;if(properMinor(g,o2))continue;mn++;printf("%s n=%d m=%d conform=%d alpha=%d deg",g6(g).c_str(),g.n,g.m(),conform(g),indep(g));for(int i=0;i<g.n;i++)printf(" %d",__builtin_popcount(g.a[i]));puts("");fflush(stdout);}}}
 fprintf(stderr,"tried %ld 4conn-nonham %ld minimal %ld\n",t,c,mn);}
