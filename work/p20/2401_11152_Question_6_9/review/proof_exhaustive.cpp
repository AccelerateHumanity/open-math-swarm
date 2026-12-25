// Independent exhaustive/random check of: connected complexes of m 4-simplices, s unglued facets, k interior vertices:
//   s>=1: 4k <= 3m-s+2      s=0: 4 f0 <= 3m+14
// also Lemma 1 (every vertex class has an even number of corners in unglued facets).
// m=1,2: all gluings (m=2: first gluing normalised to identity on facet 4). m=3: path tree normalised, up to 3 more gluings; 4,5 more sampled.
#include <bits/stdc++.h>
using namespace std;
int m; int P[24][4]; mt19937_64 rng(12345);
struct S{ signed char p[15]; };
static int fnd(const S&s,int x){while(s.p[x]!=x)x=s.p[x];return x;}
static void gl(S&s,int f,int g,int q){int a=f/5,i=f%5,b=g/5,j=g%5;int t=0;int Q[4],c=0;for(int y=0;y<5;y++)if(y!=j)Q[c++]=y;
  for(int x=0;x<5;x++)if(x!=i){int u=fnd(s,5*a+x),v=fnd(s,5*b+Q[P[q][t++]]);if(u!=v)s.p[max(u,v)]=min(u,v);}}
map<int,array<long long,4>> st; // s -> count, violations, tight, max k
void test(const S&s,int un){int b[15]={0};int sn=0;for(int f=0;f<5*m;f++)if(un>>f&1){sn++;for(int x=0;x<5;x++)if(x!=f%5)b[fnd(s,f/5*5+x)]++;}
  int k=0,bad=0;for(int x=0;x<5*m;x++)if(s.p[x]==x){if(!b[x])k++;if(b[x]&1)bad=1;}
  int R=sn?3*m-sn+2:3*m+14;auto&t=st[sn];t[0]++;if(4*k>R||bad)t[1]++;if(4*k==R)t[2]++;t[3]=max<long long>(t[3],k);}
void rec(const S&s,int un,int from,int left){ if(left==0){test(s,un);return;}
  for(int f=from;f<5*m;f++)if(un>>f&1)for(int g=f+1;g<5*m;g++)if(un>>g&1)for(int q=0;q<24;q++){S t=s;gl(t,f,g,q);rec(t,un&~(1<<f)&~(1<<g),f+1,left-1);}}
void show(const char*n){printf("%s\n",n);for(auto&e:st)printf("  s=%d count=%lld violations=%lld tight=%lld max_k=%lld\n",e.first,e.second[0],e.second[1],e.second[2],e.second[3]);st.clear();fflush(stdout);}
int main(){int p[4]={0,1,2,3},c=0;do{copy(p,p+4,P[c++]);}while(next_permutation(p,p+4));
  S e;for(int i=0;i<15;i++)e.p[i]=i;
  m=1;for(int r=0;r<=2;r++)rec(e,31,0,r);show("m=1 exhaustive");
  m=2;{S s=e;gl(s,4,9,0);int un=1023&~(1<<4)&~(1<<9);for(int r=0;r<=4;r++)rec(s,un,0,r);show("m=2 exhaustive");}
  m=3;{S s=e;gl(s,4,9,0);gl(s,8,14,0);int un=32767&~(1<<4)&~(1<<9)&~(1<<8)&~(1<<14);for(int r=0;r<=3;r++)rec(s,un,0,r);show("m=3 exhaustive, up to 3 extra gluings");
    for(int r=4;r<=5;r++)for(long it=0;it<60000000;it++){S t=s;int u=un;for(int j=0;j<r;j++){int L[15],n=0;for(int f=0;f<15;f++)if(u>>f&1)L[n++]=f;int a=rng()%n,b=rng()%(n-1);if(b>=a)b++;gl(t,L[a],L[b],rng()%24);u&=~(1<<L[a])&~(1<<L[b]);}test(t,u);}
    show("m=3 random, 4 and 5 extra gluings");}
}
