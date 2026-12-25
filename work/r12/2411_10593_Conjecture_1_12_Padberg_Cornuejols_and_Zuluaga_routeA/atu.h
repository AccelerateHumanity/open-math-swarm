// Almost-TU matrices: generation by inverse pivots, and search for the hole H of the conjecture.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64; typedef __m128i V;
struct M{int n; signed char a[12][12];};
static inline V vrow(const signed char*r,int n){alignas(16) signed char t[16]={0};memcpy(t,r,n);return _mm_load_si128((V*)t);}
static inline bool small(V s){ // all entries in {-1,0,1}
  return _mm_testz_si128(_mm_abs_epi8(s),_mm_set1_epi8((char)0xFE));}
// Ghouila-Houri: every row subset S (except those containing all of mask 'ex', if ex!=0) can be signed to a {0,+-1} vector
static bool gh(const V*r,int k,u64 ex){
  static thread_local vector<V> s; static thread_local vector<unsigned> id; s.clear();id.clear();
  s.push_back(_mm_setzero_si128());id.push_back(0); vector<char> ok(1u<<k,0);
  for(int i=0;i<k;i++){size_t m=s.size();
    for(size_t j=0;j<m;j++){V t=_mm_add_epi8(s[j],r[i]);unsigned d=id[j]|(1u<<i);if(small(t))ok[d]=1;s.push_back(t);id.push_back(d);
      if(j){s.push_back(_mm_sub_epi8(s[j],r[i]));id.push_back(d);if(small(s.back()))ok[d]=1;}}
    for(unsigned d=1u<<i;d<(2u<<i);d++) if(!ok[d]&&!(ex&&(d&ex)==ex)) return false;}
  return true;}
static long long det(const M&A){ // Bareiss
  long long b[12][12];int n=A.n;for(int i=0;i<n;i++)for(int j=0;j<n;j++)b[i][j]=A.a[i][j];long long p=1;int sg=1;
  for(int k=0;k<n-1;k++){if(!b[k][k]){int q=k+1;while(q<n&&!b[q][k])q++;if(q==n)return 0;for(int j=0;j<n;j++)swap(b[k][j],b[q][j]);sg=-sg;}
    for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)b[i][j]=(b[i][j]*b[k][k]-b[i][k]*b[k][j])/p;p=b[k][k];}
  return sg*b[n-1][n-1];}
static bool almostTU(const M&A){int n=A.n;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(abs(A.a[i][j])>1)return false;
  if(llabs(det(A))!=2)return false;V r[12];for(int i=0;i<n;i++)r[i]=vrow(A.a[i],n);return gh(r,n,(1u<<n)-1);}
// B = 2 A^{-1}
static bool inv2(const M&A,M&B){int n=A.n;double b[12][24];for(int i=0;i<n;i++)for(int j=0;j<n;j++){b[i][j]=A.a[i][j];b[i][j+n]=i==j;}
  for(int k=0;k<n;k++){int q=k;for(int i=k;i<n;i++)if(fabs(b[i][k])>fabs(b[q][k]))q=i;if(fabs(b[q][k])<1e-6)return false;
    for(int j=0;j<2*n;j++)swap(b[k][j],b[q][j]);double p=b[k][k];for(int j=0;j<2*n;j++)b[k][j]/=p;
    for(int i=0;i<n;i++)if(i!=k&&b[i][k]!=0){double f=b[i][k];for(int j=0;j<2*n;j++)b[i][j]-=f*b[k][j];}}
  B.n=n;for(int i=0;i<n;i++)for(int j=0;j<n;j++){double v=2*b[i][j+n];int w=lround(v);if(abs(w)!=1||fabs(v-w)>1e-6)return false;B.a[i][j]=w;}return true;}
static inline u64 mix(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;return x;}
// isomorphism-invariant hash of the support graph (row/col permutations, not transposition); collisions possible in principle
static u64 inv(const M&A){int n=A.n;unsigned r[24]={0};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A.a[i][j]){r[i]|=1u<<(n+j);r[n+j]|=1u<<i;}
  int N=2*n;u64 side[2]={0,0};
  for(int v=0;v<N;v++){u64 tot=0;for(int w=0;w<N;w++){u64 c[24],d[24];for(int i=0;i<N;i++)c[i]=1+((i<n)==(v<n));c[v]+=7;c[w]+=13;
      for(int t=0;t<5;t++){for(int i=0;i<N;i++){u64 h=0;for(unsigned m=r[i];m;m&=m-1)h+=mix(c[__builtin_ctz(m)]);d[i]=mix(h*3+c[i]);}memcpy(c,d,sizeof c);}
      u64 h=0;for(int i=0;i<N;i++)h+=mix(c[i]+5);tot+=mix(h);}
    side[v>=n]+=mix(tot);}
  return mix(side[0])*3+mix(side[1]);}
struct Holes{ // search for signed Hamilton cycles
  int n;V L[12][12][2];bool ok2[132][132];long long cnt,lim,nodes;int path[13],sg[13];vector<V> s[13];vector<unsigned> id[13];int first[13],fs[13];
  static int ix(int n,int i,int j,int e){if(i>j)swap(i,j);return 0;}
  bool add(int k,V l){ // rows so far k; signed sums in s[k]
    static thread_local vector<char> ok;ok.assign(1u<<k,0);size_t m=s[k].size();unsigned need=1u<<k,got=0;
    for(size_t j=0;j<m;j++){V a=_mm_add_epi8(s[k][j],l);if(small(a)&&!ok[id[k][j]]){ok[id[k][j]]=1;got++;}
       else {a=_mm_sub_epi8(s[k][j],l);if(small(a)&&!ok[id[k][j]]){ok[id[k][j]]=1;got++;}}}
    if(got<need)return false;
    if(k+1<n){s[k+1]=s[k];id[k+1]=id[k];for(size_t j=0;j<m;j++){s[k+1].push_back(_mm_add_epi8(s[k][j],l));id[k+1].push_back(id[k][j]|(1u<<k));
      if(id[k][j]){s[k+1].push_back(_mm_sub_epi8(s[k][j],l));id[k+1].push_back(id[k][j]|(1u<<k));}}}
    return true;}
  void rec(int k,unsigned used){nodes++; // k edges placed, path[0..k]
    if(k==n-1){if(n>2&&path[1]>path[n-1])return;for(int e=0;e<2;e++)if(add(k,L[path[n-1]][0][e])){
        int neg=e;for(int i=1;i<n;i++)neg+=sg[i];
        // det(H)!=0 iff unbalanced; entries sum 2n-2neg = 2 mod 4
        if((2*n-2*neg)%4==0)continue; sg[0]=e;if(!cnt){memcpy(first,path,sizeof path);memcpy(fs,sg,sizeof sg);}if(++cnt>=lim)return;}return;}
    for(int j=1;j<n;j++)if(!(used>>j&1))for(int e=0;e<2;e++)if(add(k,L[path[k]][j][e])){path[k+1]=j;sg[k+1]=e;rec(k+1,used|1u<<j);if(cnt>=lim)return;}}
  long long run(const M&B,long long lim_){n=B.n;lim=lim_;cnt=nodes=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int e=0;e<2;e++){
      signed char t[12];for(int q=0;q<n;q++)t[q]=(B.a[i][q]+(e?-1:1)*B.a[j][q])/2;L[i][j][e]=vrow(t,n);}
    s[0].assign(1,_mm_setzero_si128());id[0].assign(1,0);path[0]=0;rec(0,1);return cnt;}
};
// all one-step extensions A=[[1,y],[x,C+xy]] of C that are almost TU
static void cand(const M&C,vector<array<signed char,12>>&X,bool tr){ // vectors x with all minors of [x|C] but det C in {0,+-1}
  int n=C.n;V c[13];for(int j=0;j<n;j++){signed char t[12];for(int i=0;i<n;i++)t[i]=tr?C.a[j][i]:C.a[i][j];c[j]=vrow(t,n);}
  for(unsigned m=0;m<(1u<<(n-1));m++){V s=_mm_setzero_si128();for(int j=0;j<n;j++)s=(m>>j&1)?_mm_sub_epi8(s,c[j]):_mm_add_epi8(s,c[j]);
    alignas(16) signed char t[16];_mm_store_si128((V*)t,s);bool ok=true;array<signed char,12> x;x.fill(0);
    for(int i=0;i<n&&ok;i++){if(t[i]%2||abs(t[i])>2)ok=false;x[i]=t[i]/2;}if(!ok)continue;
    c[n]=vrow(x.data(),n);if(gh(c,n+1,(1u<<n)-1))X.push_back(x);}}
template<class F> static void extend(const M&C,F f,mt19937_64*rng=0){vector<array<signed char,12>>X,Y;cand(C,X,false);cand(C,Y,true);int n=C.n;
  if(rng){shuffle(X.begin(),X.end(),*rng);shuffle(Y.begin(),Y.end(),*rng);}
  for(auto&x:X)for(auto&y:Y)for(int s=1;s>=-1;s-=2){M A;A.n=n+1;A.a[0][0]=1;for(int j=0;j<n;j++)A.a[0][j+1]=y[j]*s;bool ok=true;
    for(int i=0;i<n&&ok;i++){A.a[i+1][0]=x[i];for(int j=0;j<n;j++){int v=C.a[i][j]+x[i]*y[j]*s;if(abs(v)>1){ok=false;break;}A.a[i+1][j+1]=v;}}
    if(ok&&almostTU(A))if(!f(A))return;}}
static void pr(const M&A,FILE*f=stdout){for(int i=0;i<A.n;i++){for(int j=0;j<A.n;j++)fprintf(f,"%c","-0+"[A.a[i][j]+1]);fprintf(f,i+1<A.n?" ":"\n");}}
