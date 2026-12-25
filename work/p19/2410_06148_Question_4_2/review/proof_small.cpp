// Independent finite checks. Graph on n vertices = edge mask; classes up to isomorphism found by orbit search.
// (1) n=4,5,8: every balanced colouring class x every H with Delta>=1: a copy with |c|<=2Delta-1 (witness by random walk).
// (2) n=5,6,7, all colourings, Delta>=2: "all |c|>=2Delta and both signs occur" never happens (full enumeration).
// (3) Delta=1, n=4,6,8, all colourings: exceptions to that are products c(xy)=+-g(x)g(y) and are unbalanced.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u;
int n,E,id[8][8],ea[28],eb[28];
struct P{ u t[4][256]; u operator()(u m)const{return t[0][m&255]|t[1][m>>8&255]|t[2][m>>16&255]|t[3][m>>24];} };
P mk(const int*p){P r;for(int b=0;b<4;b++)for(int v=0;v<256;v++){u o=0;for(int i=0;i<8;i++)if(v>>i&1){int e=8*b+i;if(e<E)o|=1u<<id[p[ea[e]]][p[eb[e]]];}r.t[b][v]=o;}return r;}
int Dl(u m){int d[8]={},x=0;for(int e=0;e<E;e++)if(m>>e&1){x=max(x,++d[ea[e]]);x=max(x,++d[eb[e]]);}return x;}
int main(){for(int N:{4,5,6,7,8}){n=N;E=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=E;ea[E]=i;eb[E]=j;E++;}
 vector<P> T;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int p[8];iota(p,p+8,0);swap(p[i],p[j]);T.push_back(mk(p));}
 vector<P> G;for(int i=0;i+1<n;i++){int p[8];iota(p,p+8,0);swap(p[i],p[i+1]);G.push_back(mk(p));}
 vector<bool> s(1ull<<E);vector<u> cl,st;
 for(uint64_t m=0;m<(1ull<<E);m++)if(!s[m]){cl.push_back(m);s[m]=1;st={(u)m};while(st.size()){u x=st.back();st.pop_back();for(auto&g:G){u y=g(x);if(!s[y]){s[y]=1;st.push_back(y);}}}}
 printf("n=%d classes %zu\n",n,cl.size());
 mt19937 rng(1);
 if(E%2==0){long pairs=0,bad=0,bc=0;for(u R:cl)if(__builtin_popcount(R)==E/2){bc++;for(u H:cl)if(H){int d=Dl(H),m=__builtin_popcount(H);pairs++;u h=H;bool ok=0;
   for(int k=0;k<2000000&&!ok;k++){ok=abs(2*__builtin_popcount(h&R)-m)<=2*d-1;h=T[rng()%T.size()](h);}if(!ok){bad++;printf("BAD H=%x R=%x\n",H,R);}}}
  printf(" (1) balanced classes %ld pairs %ld without witness %ld\n",bc,pairs,bad);}
 if(n>=5&&n<=7){vector<P> A;int p[8];iota(p,p+8,0);do A.push_back(mk(p));while(next_permutation(p,p+n));shuffle(A.begin(),A.end(),rng);
  long pairs=0,bad=0;for(u H:cl){int d=Dl(H),m=__builtin_popcount(H);if(d<2)continue;vector<u> C;for(auto&a:A)C.push_back(a(H));
   for(u R:cl){pairs++;bool pos=0,neg=0,small=0;for(u h:C){int c=2*__builtin_popcount(h&R)-m;if(abs(c)<2*d){small=1;break;}(c>0?pos:neg)=1;}if(!small&&pos&&neg)bad++;}}
  printf(" (2) pairs %ld exceptions %ld\n",pairs,bad);}
 if(n%2==0){long ex=0,np=0,bal=0;vector<u> M;set<u> S;for(int i=0;i<n;i+=2){}u m0=0;for(int i=0;i<n;i+=2)m0|=1u<<id[i][i+1];st={m0};S.insert(m0);while(st.size()){u x=st.back();st.pop_back();M.push_back(x);for(auto&g:G){u y=g(x);if(S.insert(y).second)st.push_back(y);}}
  for(u R:cl){bool pos=0,neg=0,small=0;for(u h:M){int c=2*__builtin_popcount(h&R)-n/2;if(abs(c)<2){small=1;break;}(c>0?pos:neg)=1;}
   if(small||!pos||!neg)continue;ex++;if(2*__builtin_popcount(R)==E)bal++;auto c=[&](int a,int b){return R>>id[a][b]&1?1:-1;};bool ok=0;
   for(int sg:{1,-1})for(int g=0;g<(1<<n);g++){bool o=1;for(int e=0;e<E&&o;e++)o=c(ea[e],eb[e])==sg*((g>>ea[e]&1)?-1:1)*((g>>eb[e]&1)?-1:1);ok|=o;}if(!ok)np++;}
  printf(" (3) matchings %zu exceptional classes %ld, not a product %ld, balanced %ld\n",M.size(),ex,np,bal);}
 fflush(stdout);}}
