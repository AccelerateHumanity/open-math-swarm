// Enumerate graphs built from an induced core H (h vertices, read as graph6) and k support vertices,
// support i carrying l_i>=1 private leaves and having neighbourhood B_i in H.  Edges between supports
// never change D (their leaves dominate them), so only (H, multiset of (l_i,B_i)) matters.
//   D / x^k = sum_{T subset H} (-1)^|T| y^{h-|N_H[T]|} prod_i ( B_i meets T ? x^{l_i-1} : y^{l_i}+x^{l_i-1} ),  y=1+x
// Prints each distinct D/x^{gamma} passing the test "all irreducible factors mod p have degree 1,2,4,8"
// (necessary for a splitting field with group C8 or Q8) for p<=61.
// usage: geng h | support_search N [res mod]      N = h + sum l_i  (h==N : no supports)
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64; typedef __m256i V;
static const int DM=17;
static bool good(const int*f,int d,int p){ // f monic degree d mod p; lower coeffs f[0..d-1]
  if(d<=2) return true;
  int a[DM]={0},b[2*DM];
  auto mul=[&](const int*u,const int*v,int*o){ memset(b,0,sizeof b);
    for(int i=0;i<d;i++) if(u[i]) for(int j=0;j<d;j++) b[i+j]+=u[i]*v[j];
    for(int i=0;i<2*d-1;i++) b[i]%=p;
    for(int i=2*d-2;i>=d;i--){int c=b[i]%p; if(c) for(int j=0;j<d;j++) b[i-d+j]=(b[i-d+j]+(p-c)*f[j])%p;}
    for(int i=0;i<d;i++) o[i]=b[i]%p; };
  // x^p
  int r[DM]={0},x[DM]={0}; r[0]=1; x[1]=1;
  for(int e=31-__builtin_clz(p);e>=0;e--){ mul(r,r,r); if(p>>e&1) mul(r,x,r);}
  // Frobenius matrix: rows x^{ip}
  static thread_local int M[DM][DM]; memset(M,0,sizeof M); M[0][0]=1;
  for(int i=1;i<d;i++) mul(M[i-1],r,M[i]);
  int c[DM]; memcpy(c,r,sizeof c);
  for(int t=1;t<8;t++){ int n[DM]={0}; for(int i=0;i<d;i++) if(c[i]) for(int j=0;j<d;j++) n[j]+=c[i]*M[i][j];
    for(int j=0;j<d;j++) c[j]=n[j]%p; }
  c[1]=(c[1]+p-1)%p;
  for(int e=1;e<d;e*=2) mul(c,c,c);
  for(int i=0;i<d;i++) if(c[i]) return false;
  return true;
}
static vector<u64> tab[8][17];
static void build(int p,int dmax){ for(int d=1;d<=dmax;d++){ u64 n=1; for(int i=0;i<d;i++) n*=p;
   tab[p][d].assign(n/64+1,0); int f[DM]={0};
   for(u64 i=0;i<n;i++){ if(good(f,d,p)) tab[p][d][i>>6]|=1ull<<(i&63); int j=0; while(j<d&&++f[j]==p) f[j++]=0; } } }
static inline bool look(const unsigned short*c,int d,int p){ u64 i=0; for(int j=d-1;j>=0;j--) i=i*p+c[j]%p; return tab[p][d][i>>6]>>(i&63)&1; }
int N,h; u64 total=0,pass0=0; int D3=11,D5=9,D7=7;
struct Hs{size_t operator()(const array<unsigned short,16>&a)const{u64 r=1;for(auto v:a)r=(r^v)*0x9E3779B97F4A7C15ull,r^=r>>29;return r;}};
unordered_map<array<unsigned short,16>,string,Hs> out; unordered_set<array<unsigned short,16>,Hs> seen;
string g6; vector<pair<int,int>> sup;
static inline void test(V v,int l,int B){
  total++; alignas(32) unsigned short c[16]; _mm256_store_si256((V*)c,v);
  int m2=_mm256_movemask_epi8(_mm256_packs_epi16(_mm256_slli_epi16(v,15),_mm256_setzero_si256()));
  int bits=(m2&255)|((m2>>8)&0xff00);
  if(!(tab[2][N][(bits&((1<<N)-1))>>6]>>(bits&63)&1)) return;
  int s=0; while(!c[s]) s++; const unsigned short*q=c+s; int d=N-s;
  if(d<8) return;
  if(d<=D3&&!look(q,d,3)) return;
  if(d<=D5&&!look(q,d,5)) return;
  if(d<=D7&&!look(q,d,7)) return;
  pass0++;
  static const int P[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
  int f[DM];
  for(int p:P){ if((p==3&&d<=D3)||(p==5&&d<=D5)) continue; for(int i=0;i<=d;i++) f[i]=q[i]%p; if(!good(f,d,p)) return; }
  array<unsigned short,16> k{}; for(int i=0;i<=d;i++) k[i]=q[i];
  if(out.count(k)) return;
  string w=g6+" "+to_string(h); for(auto&t:sup) w+=" "+to_string(t.first)+":"+to_string(t.second); if(l) w+=" "+to_string(l)+":"+to_string(B);
  out[k]=w; printf("%d",d); for(int i=0;i<=d;i++) printf(" %d",k[i]); printf(" | %s\n",w.c_str()); fflush(stdout);
}
static inline V sh(V v){ V t=_mm256_permute2x128_si256(v,v,0x08); return _mm256_alignr_epi8(v,t,14); } // times x
static inline V my(V v){ return _mm256_add_epi16(v,sh(v)); }
static void rec(vector<V>&w,int left,int l0,int B0){
  int S=1<<h;
  if(left==0){ V a=_mm256_setzero_si256(); for(auto&v:w) a=_mm256_add_epi16(a,v); test(a,0,0); return; }
  // last support with l=left
  if(left>=l0){ static thread_local vector<V> z; z=w; for(int b=0;b<h;b++) for(int s=0;s<S;s++) if(s>>b&1) z[s]=_mm256_add_epi16(z[s],z[s^(1<<b)]);
    V a=z[S-1]; for(int i=1;i<left;i++) a=sh(a);
    int st=left==l0?B0:1;
    for(int B=st;B<S;B++){ V t=z[(S-1)^B]; for(int i=0;i<left;i++) t=my(t); test(_mm256_add_epi16(a,t),left,B);} }
  for(int l=l0;2*l<=left;l++) for(int B=(l==l0?B0:1);B<S;B++){
    vector<V> n(S); for(int T=0;T<S;T++){ V a=w[T],t=w[T]; for(int i=1;i<l;i++) a=sh(a); if(!(T&B)){ for(int i=0;i<l;i++) t=my(t); a=_mm256_add_epi16(a,t);} n[T]=a; }
    sup.push_back({l,B}); rec(n,left-l,l,B); sup.pop_back(); }
}
int main(int ac,char**av){ N=atoi(av[1]); int res=ac>2?atoi(av[2]):0,mod=ac>3?atoi(av[3]):1;
  build(2,min(N,15)); build(3,min(N,D3)); build(5,min(N,D5));  D7=0;
  char buf[256]; long cnt=0;
  while(fgets(buf,256,stdin)){ if(cnt++%mod!=res) continue; buf[strcspn(buf,"\n")]=0; g6=buf; h=buf[0]-63; int N1[16]; for(int i=0;i<h;i++) N1[i]=1<<i;
    int k=0; for(int j=1;j<h;j++) for(int i=0;i<j;i++,k++) if((buf[1+k/6]-63)>>(5-k%6)&1) N1[i]|=1<<j,N1[j]|=1<<i;
    int S=1<<h; vector<V> w(S); vector<int> nb(S,0); V pw[16]; { alignas(32) unsigned short o[16]={1}; pw[0]=_mm256_load_si256((V*)o); for(int i=1;i<16;i++) pw[i]=my(pw[i-1]); }
    for(int T=0;T<S;T++){ if(T) nb[T]=nb[T&(T-1)]|N1[__builtin_ctz(T)]; V v=pw[h-__builtin_popcount(nb[T])]; w[T]=__builtin_popcount(T)&1?_mm256_sub_epi16(_mm256_setzero_si256(),v):v; }
    rec(w,N-h,1,1);
  }
  fprintf(stderr,"N=%d h=%d graphs=%ld total=%llu pass0=%llu out=%zu\n",N,h,cnt,total,pass0,out.size());
}
