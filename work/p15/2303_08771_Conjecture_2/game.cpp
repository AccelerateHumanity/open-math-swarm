// Builder/Painter game: Builder attaches (many copies of) a new vertex to a k-set S; Painter picks an injective
// colour pattern p on S with p_j not in E(s_j,s_l). Builder wins when no pattern is legal. c colours.
#include <bits/stdc++.h>
using namespace std;
int K,C,R,B; long long nodes=0,LIM;
struct St{ int n; vector<array<int,16>> comp; int fresh; };
struct Mv{ array<int,8> s; int cnt; };
static inline int E(const St&t,int a,int b){int m=0;for(int i=0;i<C;i++)if(t.comp[a][i]==t.comp[b][i])m|=1<<i;return m;}
static int cntSDR(int*L,int j,int used,int cap){ if(j==K)return 1;int r=0;for(int m=L[j]&~used;m;m&=m-1){r+=cntSDR(L,j+1,used|(m&-m),cap-r);if(r>=cap)return r;}return r;}
static void enumS(int*L,int j,int used,array<int,8>&p,vector<array<int,8>>&o){ if(j==K){o.push_back(p);return;}
 for(int m=L[j]&~used;m;m&=m-1){p[j]=__builtin_ctz(m);enumS(L,j+1,used|(m&-m),p,o);}}
void add(St&t,const array<int,8>&s,const array<int,8>&p){ for(int r=0;r<R;r++){array<int,16>a;for(int i=0;i<C;i++)a[i]=t.fresh++;for(int j=0;j<K;j++)a[p[j]]=t.comp[s[j]][p[j]];t.comp.push_back(a);t.n++;}}
int best=99;
int win(St&t,int d,int pd){ nodes++; if(nodes>LIM)return -1;
 int n=t.n; vector<vector<int>>e(n,vector<int>(n)); for(int a=0;a<n;a++)for(int b=0;b<n;b++)e[a][b]=E(t,a,b);
 vector<Mv> mv; array<int,8>s; int cap=d<=1?1:60; bool w=false;
 set<vector<int>> seen;
 function<void(int,int)> rec=[&](int j,int st){ if(w)return; if(j==K){int L[8];for(int a=0;a<K;a++){int m=0;for(int b=0;b<K;b++)if(a!=b)m|=e[s[a]][s[b]];L[a]=((1<<C)-1)&~m;}
   int c=cntSDR(L,0,0,cap); if(c==0){w=true;Mv q;q.s=s;q.cnt=0;mv.assign(1,q);return;} if(c<cap){Mv q;q.s=s;q.cnt=c;mv.push_back(q);} return;}
  for(int v=st;v<n;v++){s[j]=v;rec(j+1,v+1);} };
 rec(0,0);
 if(w)return 1; if(d<=1)return 0;
 // shuffle ties to diversify
 static mt19937 rg(1); shuffle(mv.begin(),mv.end(),rg);
 stable_sort(mv.begin(),mv.end(),[](const Mv&a,const Mv&b){return a.cnt<b.cnt;});
 if((int)mv.size()>B)mv.resize(B);
 for(auto&m:mv){int L[8];for(int a=0;a<K;a++){int q=0;for(int b=0;b<K;b++)if(a!=b)q|=e[m.s[a]][m.s[b]];L[a]=((1<<C)-1)&~q;}
  vector<array<int,8>>o;array<int,8>p;enumS(L,0,0,p,o); bool all=true;
  for(auto&q:o){St u=t;add(u,m.s,q);int r=win(u,d-1,pd+1);if(r<0)return -1;if(!r){all=false;break;}}
  if(pd==0)fprintf(stderr,"root move cnt %d -> %d nodes %lld\n",m.cnt,(int)all,nodes);
  if(all)return 1;}
 return 0;}
int main(int ac,char**av){K=atoi(av[1]);C=atoi(av[2]);R=atoi(av[3]);B=atoi(av[4]);int D=atoi(av[5]);LIM=atoll(av[6]);
 St t;t.n=K;t.fresh=0;for(int v=0;v<K;v++){array<int,16>a;for(int i=0;i<C;i++)a[i]=t.fresh++;t.comp.push_back(a);}
 array<int,8>s,p;for(int j=0;j<K;j++){s[j]=j;p[j]=j;}add(t,s,p);for(int j=0;j<K;j++){s[j]=K+j;p[j]=K+j;}
 if(C==2*K)add(t,s,p);
 for(int d=1;d<=D;d++){nodes=0;int r=win(t,d,0);printf("k=%d c=%d depth %d win=%d nodes=%lld\n",K,C,d,r,nodes);fflush(stdout);if(r==1)break;}}
