// for all pairs of listed graphs find independent set in G[]H of size >= theta*theta; report failures
#include <bits/stdc++.h>
using namespace std;
struct Gr{int n,t;vector<vector<int>>a;string s;};
mt19937 rng(1);
int ls(const vector<vector<int>>&A,int target,int iters,vector<char>&best){int N=A.size();vector<char>in(N,0);vector<int>c(N,0),tabu(N,0);int sz=0,bs=0;
 for(int it=1;it<=iters;it++){int bc=99,cnt=0,p=-1;for(int v=0;v<N;v++)if(!in[v]&&(tabu[v]<it||c[v]==0)){if(c[v]<bc)bc=c[v],cnt=0;if(c[v]==bc&&rng()%++cnt==0)p=v;}
  if(p<0)continue; for(int u:A[p])if(in[u]){in[u]=0;sz--;tabu[u]=it+5+rng()%8;for(int w:A[u])c[w]--;}
  in[p]=1;sz++;for(int w:A[p])c[w]++; if(sz>bs){bs=sz;best=in;if(bs>=target)return bs;}}
 return bs;}
vector<Gr> rd(const char*f){vector<Gr>L;ifstream i(f);int n,t,al,g;string s;while(i>>n>>t>>al>>g>>s){Gr x;x.n=n;x.t=g;x.s=s;x.a.resize(n);int k=0;for(int j=1;j<n;j++)for(int q=0;q<j;q++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)x.a[j].push_back(q),x.a[q].push_back(j);L.push_back(x);}return L;}
int main(int c,char**v){auto X=rd(v[1]),Y=rd(v[2]);bool same=!strcmp(v[1],v[2]);int it=atoi(v[3]);long np=0,bad=0;map<int,long>sl;
 for(size_t i=0;i<X.size();i++)for(size_t j=same?i:0;j<Y.size();j++){auto&G=X[i];auto&H=Y[j];int N=G.n*H.n;vector<vector<int>>A(N);
  for(int g=0;g<G.n;g++)for(int h=0;h<H.n;h++){for(int q:G.a[g])A[g*H.n+h].push_back(q*H.n+h);for(int q:H.a[h])A[g*H.n+h].push_back(g*H.n+q);}
  vector<char>b;int T=G.t*H.t,r=ls(A,T,it,b);int chk=0;for(int x=0;x<N;x++)if(b[x]){chk++;for(int y:A[x])if(b[y])abort();}if(chk!=r)abort();np++;
  if(r<T){bad++;printf("FAIL %s %s target %d found %d\n",G.s.c_str(),H.s.c_str(),T,r);}}
 printf("pairs %ld bad %ld\n",np,bad);}
