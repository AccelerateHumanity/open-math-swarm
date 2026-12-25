// independent set of size t(G)t(H) in G[]H as disjoint-on-edges family (S_h) of independent sets of G; row re-optimisation via MIS table
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <fstream>
#include <string>
using namespace std;
struct Gr{int n,t,g;int a[10];string s;unsigned char*mis;};
static unsigned long long X=88172645463325252ull;inline unsigned rnd(unsigned m){X^=X<<13;X^=X>>7;X^=X<<17;return (X>>20)%m;}
#define pc __builtin_popcount
int pick(const Gr&G,int A){int S=0;while(A){int k=G.mis[A],r=rnd(G.n);for(int i=0;;i++){int v=(r+i)%G.n;if((A>>v&1)&&G.mis[A&~G.a[v]&~(1<<v)]==k-1){S|=1<<v;A&=~G.a[v]&~(1<<v);break;}}}return S;}
bool solve(const Gr&G,const Gr&H,int T,int iters,int&best){int F=(1<<G.n)-1;int S[10]={0},B[10];int sz=0;best=0;
 auto opt=[&](int h){int f=0;for(int w=0;w<H.n;w++)if(H.a[h]>>w&1)f|=S[w];sz-=pc(S[h]);S[h]=pick(G,F&~f);sz+=pc(S[h]);};
 int r=rnd(H.n);for(int i=0;i<H.n;i++)opt((r+i)%H.n);
 int cur=0;
 for(int it=0;;it++){
  for(int p=0;p<2;p++){int r=rnd(H.n);for(int i=0;i<H.n&&sz<T;i++)opt((r+i)%H.n);}
  if(sz>best)best=sz;
  if(sz>=T){int c=0;for(int h=0;h<H.n;h++){c+=pc(S[h]);for(int v=0;v<G.n;v++)if((S[h]>>v&1)&&(S[h]&G.a[v]))abort();for(int w=0;w<H.n;w++)if((H.a[h]>>w&1)&&(S[h]&S[w]))abort();}if(c<T)abort();return true;}
  if(it>=iters)return false;
  if(sz>=cur||rnd(20)==0){cur=sz;for(int h=0;h<H.n;h++)B[h]=S[h];}else{sz=cur;for(int h=0;h<H.n;h++)S[h]=B[h];}
  int k=1+rnd(2);while(k--){int h=rnd(H.n);int I=pick(G,F);if(rnd(2)){I=S[h];int v=rnd(G.n);I=(I&~G.a[v])|1<<v;}
   S[h]=I;for(int w=0;w<H.n;w++)if(H.a[h]>>w&1)S[w]&=~I;sz=0;for(int w=0;w<H.n;w++)sz+=pc(S[w]);}
 }}
int main(int c,char**v){int R=atoi(v[2]),M=atoi(v[3]);vector<Gr>L;ifstream f(v[1]);int n,t,al,g;string s;
 while(f>>n>>t>>al>>g>>s){Gr x;x.n=n;x.t=t;x.g=g;x.s=s;for(int&q:x.a)q=0;int b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((s[1+b/6]-63)>>(5-b%6)&1)x.a[i]|=1<<j,x.a[j]|=1<<i;
  x.mis=(unsigned char*)calloc(1<<n,1);for(int S=1;S<1<<n;S++){int u=31-__builtin_clz(S);x.mis[S]=max(x.mis[S^(1<<u)],(unsigned char)(1+x.mis[S&~x.a[u]&~(1<<u)]));}
  if(x.mis[(1<<n)-1]!=al)abort();L.push_back(x);}
 long np=0,bad=0;
 for(size_t i=0;i<L.size();i++)if((int)(i%M)==R)for(size_t j=i;j<L.size();j++){np++;int T=L[i].t*L[j].t,b1,b2=0;
  if(solve(L[i],L[j],T,300,b1)||solve(L[j],L[i],T,300,b2)||solve(L[i],L[j],T,20000,b1)||solve(L[j],L[i],T,20000,b2))continue;
  bad++;printf("FAIL %s %s t %d %d g %d %d target %d best %d\n",L[i].s.c_str(),L[j].s.c_str(),L[i].t,L[j].t,L[i].g,L[j].g,T,max(b1,b2));fflush(stdout);}
 printf("pairs %ld bad %ld\n",np,bad);}
