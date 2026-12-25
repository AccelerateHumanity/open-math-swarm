// Exhaustive search for recursive atom orderings (CL-shellability) of D_S(lambda).
// usage: rao m dual(0/1) [i n]   all consistent forests on m nodes, all multiplicity patterns
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef bitset<5100> B; typedef unsigned long long u64;
int m,dual_; long long posets=0,bad=0,steps=0,gaveup=0; const long long CAP=20000000;
struct Ctx{ int N; vector<V> cov; vector<B> up; // up[x]={z>=x}
  vector<unordered_map<u64,char>> memo; long long st=0; bool over=false;
  // atoms of x indexed; F mask of forced-first atoms
  bool rao(int x,u64 F){ V&c=cov[x]; int k=c.size(); if(k==0)return true; auto it=memo[x].find(F); if(it!=memo[x].end())return it->second;
    unordered_set<u64> dead; bool r=dfs(x,F,0,B(),dead); memo[x][F]=r; return r;}
  bool dfs(int x,u64 F,u64 E,B U,unordered_set<u64>&dead){ V&c=cov[x];int k=c.size(); if(E==((k==64)?~0ull:((1ull<<k)-1)))return true;
    if(dead.count(E))return false; if(++st>CAP){over=true;return false;}
    u64 cand=(F&~E)?(F&~E):(((k==64)?~0ull:((1ull<<k)-1))&~E);
    for(int j=0;j<k;j++)if(cand>>j&1){int a=c[j]; u64 Fj=0;B cov2; for(size_t q=0;q<cov[a].size();q++)if(U[cov[a][q]]){Fj|=1ull<<q;cov2|=up[cov[a][q]];}
      if(E&&(((up[a]&U)&~cov2).any()))continue; if(!rao(a,Fj))continue; if(dfs(x,F,E|1ull<<j,U|up[a],dead))return true; if(over)return false;}
    dead.insert(E);return false;}
};
void build(const V&A,const V&mult,vector<V>&P){int g=mult.size();V x(m),rem=mult;function<void(int)> rec=[&](int p){if(p==m){P.push_back(x);return;}int lo=0;for(int q=A[p];q<p;q++)lo=max(lo,x[q]);for(int c=lo;c<g;c++)if(rem[c]){rem[c]--;x[p]=c;rec(p+1);rem[c]++;}};rec(0);}
void run(const V&A,const V&mult){int g=mult.size();vector<V>P;build(A,mult,P);int N=P.size();if(N<=2){posets++;return;}
  auto inv=[&](const V&y){int r=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)r+=y[i]>y[j];return r;};
  sort(P.begin(),P.end(),[&](const V&a,const V&b){int i=inv(a),j=inv(b);return i!=j?(dual_?i>j:i<j):a<b;});
  if(N>5100){printf("too big\n");exit(1);}
  vector<V>K(N);for(int i=0;i<N;i++)for(int c=0;c<g-1;c++){int r=0;for(int k=0;k<m-1;k++){r+=P[i][k]<=c;K[i].push_back(dual_?-r:r);}}
  Ctx X;X.N=N;X.cov.resize(N);X.up.resize(N);X.memo.resize(N);
  for(int i=0;i<N;i++)for(int j=i;j<N;j++){bool ok=true;for(size_t q=0;q<K[i].size()&&ok;q++)ok=K[i][q]>=K[j][q];if(ok)X.up[i][j]=1;}
  for(int i=0;i<N;i++){B r=X.up[i];r[i]=0;while(r.any()){int j=r._Find_first();X.cov[i].push_back(j);r&=~X.up[j];} if(X.cov[i].size()>60){puts("many atoms");exit(1);}}
  bool ok=X.rao(0,0);steps+=X.st;posets++;
  if(X.over){gaveup++;printf("GAVEUP N=%d a=",N);for(int q:A)printf("%d",q+1);printf(" mult=");for(int q:mult)printf("%d",q);puts("");}
  else if(!ok){bad++;if(bad<40){printf("NOTCL N=%d a=",N);for(int q:A)printf("%d",q+1);printf(" mult=");for(int q:mult)printf("%d",q);puts("");fflush(stdout);}}}
int main(int c,char**v){m=atoi(v[1]);dual_=atoi(v[2]);int I=c>3?atoi(v[3]):0,n=c>4?atoi(v[4]):1;
  vector<V>F;V A(m);function<void(int)>rec=[&](int p){if(p==m){F.push_back(A);return;}int a=p;while(true){A[p]=a;rec(p+1);if(a==0)break;a=A[a-1];}};rec(0);
  vector<V>L;for(int s=0;s<(1<<(m-1));s++){V x;int r=1;for(int i=0;i<m-1;i++)if(s>>i&1){x.push_back(r);r=1;}else r++;x.push_back(r);L.push_back(x);}
  long t=0;for(auto&l:L)for(auto&f:F)if(t++%n==I)run(f,l);
  printf("m=%d dual=%d posets=%lld notCL=%lld gaveup=%lld steps=%lld\n",m,dual_,posets,bad,gaveup,steps);}
