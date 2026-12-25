// Independent check of the steps of the proof. A[v] = out-neighbour mask of v.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef vector<u> G;
static void analyse(const G&A,vector<char>&kp,vector<char>&good){int n=A.size();u N=1u<<n;
 vector<char> ker(N,0),loc(N,0);kp.assign(N,0);good.assign(N,0);
 vector<char> ind(N,1);vector<u> dom(N,0); // dom: in-neighbours of K
 for(u K=0;K<N;K++)for(int v=0;v<n;v++){ if(K>>v&1){ if(A[v]&K)ind[K]=0;} if(A[v]&K)dom[K]|=1u<<v;}
 for(u S=0;S<N;S++){ for(u K=S;;K=(K-1)&S){ if(ind[K]&&((S&~K&~dom[K])==0)){ker[S]=1;break;} if(!K)break;}
  if(!S)loc[S]=1; for(int v=0;v<n&&!loc[S];v++)if(S>>v&1){bool ok=1;for(int x=0;x<n;x++)if((S&A[v])>>x&1)if(!(A[x]>>v&1))ok=0;loc[S]=ok;}
  bool a=ker[S],b=loc[S];for(int v=0;v<n;v++)if(S>>v&1){a=a&&kp[S^(1u<<v)];b=b&&good[S^(1u<<v)];}kp[S]=a;good[S]=b;}}
static int part(const vector<char>&kp){u N=kp.size();vector<int>f(N,99);f[0]=0;for(u S=1;S<N;S++){u l=S&-S;for(u K=S;K;K=(K-1)&S)if((K&l)&&kp[K])f[S]=min(f[S],f[S^K]+1);}return f[N-1];}
static G comp(const G&A){int n=A.size();G T(n,0);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){bool x=A[a]>>b&1,y=A[b]>>a&1;if(y&&!x)T[b]|=1u<<a;else T[a]|=1u<<b;}return T;}
long bad=0;int mx[12];
static void test(const G&A){int n=A.size();vector<char>k,g,kt,gt;analyse(A,k,g);G T=comp(A);analyse(T,kt,gt);
 for(u S=0;S<k.size();S++){if(g[S]&&!k[S])bad++;if(kt[S]&&!g[S])bad++;if(kt[S]!=gt[S])bad++;
  int c=__builtin_popcount(S);if(c&&!(c&(c-1))){int j=__builtin_ctz(c),b=0;for(u R=S;R;R=(R-1)&S)if(g[R])b=max(b,__builtin_popcount(R));if(b<j+1)bad++;}}
 int p=part(k),q=part(kt);if(p>q)bad++;for(int j=0;j<6;j++)if(p*(j+1)>n+(1<<j)*(j+1))bad++;mx[n]=max(mx[n],q);}
static int trans(const G&A,u S){int b=0;for(u r=S;r;r&=r-1){int v=__builtin_ctz(r);b=max(b,1+trans(A,S&A[v]));}return b;}
int main(){mt19937_64 r(7);
 for(int n=1;n<=5;n++){int m=n*(n-1)/2;long c=0;for(long x=0;x<(1L<<2*m);x++){G A(n,0);int i=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++,i+=2){if(x>>i&1)A[a]|=1u<<b;if(x>>i>>1&1)A[b]|=1u<<a;}test(A);c++;}printf("all digraphs n=%d: %ld, bad=%ld, max kp %d\n",n,c,bad,mx[n]);fflush(stdout);}
 for(int n=6;n<=9;n++){for(int t=0;t<4000;t++){int p=1+r()%9;G A(n,0);for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&(int)(r()%10)<p)A[a]|=1u<<b;test(A);}printf("random n=%d bad=%ld\n",n,bad);}
 for(int q:{3,7,11}){G A(q,0);for(int a=0;a<q;a++)for(int d=1;d<q;d++)A[a]|=1u<<((a+d*d)%q);vector<char>k,g;analyse(A,k,g);printf("Paley %d kp=%d\n",q,part(k));}
 // counting lemma, n=5: tables making (e0..e_{k-1}) transitive = fraction 2^-C(k,2) for injective e
 for(int k=2;k<=5;k++){long c=0;int e[5]={3,0,4,1,2};for(int x=0;x<1024;x++){int M[5][5]={};int i=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++,i++)(x>>i&1?M[a][b]:M[b][a])=1;bool ok=1;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)ok&=M[e[j]][e[i]];c+=ok;}printf("count k=%d: %ld expected %d\n",k,c,1024>>(k*(k-1)/2));}
 int w=0;for(int t=0;t<200;t++){int n=32;G A(n,0);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(r()&1)A[a]|=1u<<b;else A[b]|=1u<<a;w=max(w,trans(A,~0u));}printf("n=32: largest transitive set over 200 random tournaments %d (< 13 needed)\n",w);
 // arithmetic in both bounds
 long e=0;for(long n=2;n<=5000000;n++){int L=63-__builtin_clzl(n),k=L/2;double l=log((double)n);if(double(n)/(k+1)+(1L<<k)>4*n/l)e++;if(!(n<(1L<<(L+1)))||(2*L+3)*(2*L+2)/2!=(L+1)*(2*L+3))e++;if(log(2.)/4*n/l>double(n)/(2*L+2)*(1+1e-12))e++;}printf("arithmetic failures n<=5e6: %ld\n",e);}
