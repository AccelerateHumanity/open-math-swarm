// Exact check (integer arithmetic in Z[phi], phi^2=phi+1; no floating point) of
//   I(w) is contained in pbr(J(w)) for every w in W,
// J(w) = {a in I(w) : {h <=_R w : a not in I(h)} has a greatest element}.
// For every (w,b) an explicit palindrome t_1..t_l..t_1 with roots in J(w) is found and then
// re-verified straight from the definition (product equals t_b, lengths strictly increase).
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std; typedef unsigned long long u64; typedef long long ll;
struct Z{ll a,b;}; // a+b*phi
static Z operator+(Z x,Z y){return{x.a+y.a,x.b+y.b};} static Z operator*(Z x,Z y){return{x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b};}
static Z neg(Z x){return{-x.a,-x.b};}
static int sgn(Z x){ // sign of 2a+b + b sqrt5
  ll p=2*x.a+x.b,q=x.b; if(!p&&!q)return 0; if(p>=0&&q>=0)return 1; if(p<=0&&q<=0)return -1; ll d=p*p-5*q*q; return p>0?(d>0?1:-1):(d>0?-1:1);}
int n; Z A[8][8];
int main(int c,char**v){ string T=v[1]; n=atoi(v[2]);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]={i==j?2:0,0};
 auto E=[&](int i,int j,Z x,Z y){A[i][j]=neg(x);A[j][i]=neg(y);}; Z one{1,0},two{2,0},phi{0,1};
 if(T=="D"){for(int i=0;i+2<n;i++)E(i,i+1,one,one);E(n-3,n-1,one,one);} else for(int i=0;i+1<n;i++)E(i,i+1,one,one);
 if(T=="B")E(n-2,n-1,one,two); if(T=="F")E(1,2,one,two); if(T=="H")E(0,1,phi,phi);
 typedef vector<Z> V; auto lt=[&](const V&x,const V&y){for(int i=0;i<n;i++){if(x[i].a!=y[i].a)return x[i].a<y[i].a;if(x[i].b!=y[i].b)return x[i].b<y[i].b;}return false;};
 map<V,int,decltype(lt)> ix(lt); vector<V> R; vector<vector<int>> S(n); // S[i][r] signed image
 auto sr=[&](int i,V x){Z s{0,0};for(int j=0;j<n;j++)s=s+A[i][j]*x[j];x[i]=x[i]+neg(s);return x;};
 for(int i=0;i<n;i++){V e(n,Z{0,0});e[i]=one;ix[e]=R.size();R.push_back(e);}
 for(size_t q=0;q<R.size();q++)for(int i=0;i<n;i++)if((int)q!=i){V x=sr(i,R[q]);for(Z z:x)if(sgn(z)<0){puts("sign error");return 1;}if(!ix.count(x)){ix[x]=R.size();R.push_back(x);}}
 int N=R.size(); if(N>62)return 2;
 for(int i=0;i<n;i++)for(int r=0;r<N;r++)S[i].push_back(r==i?-(i+1):ix[sr(i,R[r])]+1);
 typedef vector<signed char> P; // P[r]= signed image of root r
 auto ap=[&](const P&p,int s){int x=p[abs(s)-1];return s>0?x:-x;};
 auto comp=[&](const P&p,const P&q){P o(N);for(int r=0;r<N;r++)o[r]=ap(p,q[r]);return o;}; // p after q
 vector<P> sp(n);for(int i=0;i<n;i++)for(int r=0;r<N;r++)sp[i].push_back(S[i][r]);
 vector<P> t(N);vector<char>have(N,0);for(int i=0;i<n;i++){t[i]=sp[i];have[i]=1;}
 for(bool ch=true;ch;){ch=false;for(int r=0;r<N;r++)if(have[r])for(int i=0;i<n;i++){int z=abs(S[i][r])-1;if(!have[z]){t[z]=comp(sp[i],comp(t[r],sp[i]));have[z]=1;ch=true;}}}
 for(int r=0;r<N;r++){if(!have[r]||t[r][r]!=-(r+1))return 3;}
 P id(N);for(int r=0;r<N;r++)id[r]=r+1;
 map<P,int> num;vector<P>W{id};num[id]=0;for(size_t q=0;q<W.size();q++)for(int i=0;i<n;i++){P x=comp(W[q],sp[i]);if(!num.count(x)){num[x]=W.size();W.push_back(x);}}
 int M=W.size(); vector<u64> I(M,0);vector<int>L(M,0);
 for(int w=0;w<M;w++)for(int r=0;r<N;r++)if(W[w][r]<0){I[w]|=1ull<<(-W[w][r]-1);L[w]++;}
 vector<vector<int>> mul(M,vector<int>(N));for(int w=0;w<M;w++)for(int r=0;r<N;r++)mul[w][r]=num.at(comp(W[w],t[r]));
 // BFS order of W is by length. mx[w][a] = greatest h<=_R w avoiding a, or -1
 vector<vector<int>> mx(M,vector<int>(N,-1));vector<u64>J(M,0);
 for(int w=0;w<M;w++)for(int a=0;a<N;a++){if(!(I[w]>>a&1)){mx[w][a]=w;continue;}
  bool ok=true;int best=-1;vector<int>cd;for(int i=0;i<n&&ok;i++)if(W[w][i]<0){int x=mul[w][i];if(x>=w)return 4;int m=mx[x][a];if(m<0)ok=false;else{cd.push_back(m);if(best<0||L[m]>L[best])best=m;}}
  if(ok)for(int m:cd)if(I[m]&~I[best])ok=false; if(ok){mx[w][a]=best;J[w]|=1ull<<a;}}
 long tot=0,triv=0,bad=0,maxl=0;vector<int>seen(M,-1),par(M),lab(M);int st=0;
 for(int w=0;w<M;w++)for(int b=0;b<N;b++)if(I[w]>>b&1){tot++;if(J[w]>>b&1){triv++;continue;}
  st++;u64 Ib=I[mul[0][b]];vector<int>Q{0};seen[0]=st;par[0]=-1;int endu=-1,enda=-1;
  for(size_t i=0;i<Q.size()&&endu<0;i++){int u=Q[i];for(u64 x=J[w];x;x&=x-1){int a=__builtin_ctzll(x);int r=W[u][a];if(r<0||!(Ib>>(r-1)&1))continue;if(r-1==b){endu=u;enda=a;break;}
    int z=mul[u][a];if(seen[z]!=st){seen[z]=st;par[z]=u;lab[z]=a;Q.push_back(z);}}}
  if(endu<0){bad++;printf("FAIL w=%d b=%d\n",w,b);continue;}
  vector<int>p;for(int u=endu;par[u]>=0;u=par[u])p.push_back(lab[u]);reverse(p.begin(),p.end());
  vector<int>word=p;word.push_back(enda);word.insert(word.end(),p.rbegin(),p.rend());maxl=max(maxl,(long)word.size());
  int u=0;for(int a:word){if(!(J[w]>>a&1)){puts("label error");return 5;}int z=mul[u][a];if(L[z]<=L[u]){puts("length error");return 6;}u=z;}
  if(u!=mul[0][b]){puts("product error");return 7;}}
 printf("%s%d: |Phi+|=%d |W|=%d pairs (w,b in I(w)) %ld, b in J(w) %ld, longest palindrome used %ld, FAILURES %ld\n",T.c_str(),n,N,M,tot,triv,maxl,bad);
}
