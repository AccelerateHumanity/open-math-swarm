// Annealing over preference profiles invariant under a group H acting freely on men and women.
// usage: sa table.txt r seconds seed T0 T1 steps ; n=|H|*r<=16
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64;
static u64 s[2]; static inline u64 rnd(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static double ur(){return (rnd()>>11)*0x1p-53;}
int h,r,n; int mul[16][16],inv_[16]; int mr[16][16],wr[16][16];
__m256i C[16][16], tailm[17];
static u64 dfs(int m,__m256i av){
  alignas(32) unsigned short v[16]; _mm256_store_si256((__m256i*)v,av);
  if(m==n-1) return __builtin_popcount(v[m]);
  if(!_mm256_testz_si256(_mm256_cmpeq_epi16(av,_mm256_setzero_si256()),tailm[m])) return 0;
  u64 c=0; for(unsigned x=v[m];x;x&=x-1) c+=dfs(m+1,_mm256_and_si256(av,C[m][__builtin_ctz(x)])); return c;}
int sg[16][16],ta[16][16]; // rank arrays by (orbit)*h+elt
int cc=-1; // gender-swap symmetry with S^2 = left mult by cc
void build(){
  if(cc>=0)for(int j=0;j<r;j++)for(int i=0;i<r;i++)for(int d=0;d<h;d++)ta[j][i*h+d]=sg[j][i*h+mul[d][inv_[cc]]];
  for(int i=0;i<r;i++)for(int g=0;g<h;g++)for(int j=0;j<r;j++)for(int k=0;k<h;k++){int d=mul[inv_[g]][k];
    mr[i*h+g][j*h+k]=sg[i][j*h+d]; wr[j*h+k][i*h+g]=ta[j][i*h+d];}}
u64 count(){ build();
  // P[m][w]: women m prefers to w; Wm[m][a]: women preferring m to a; L[a][w]: women a likes less than w
  static unsigned short P[16][16],Wm[16][16],L[16][16]; const unsigned full=(1u<<n)-1;
  for(int m=0;m<n;m++){ unsigned short at[16]; for(int w=0;w<n;w++)at[mr[m][w]]=w; unsigned q=0;
    for(int k=0;k<n;k++){int w=at[k];P[m][w]=q;q|=1u<<w;L[m][w]=full&~q;}
    for(int a=0;a<n;a++){unsigned x=0;for(int b=0;b<n;b++)x|=(unsigned)(wr[b][m]<wr[b][a])<<b;Wm[m][a]=x;}}
  for(int m=0;m<n;m++)for(int w=0;w<n;w++){ alignas(32) unsigned short v[16]={0}; unsigned p=P[m][w],no=1u<<w;
    for(int a=0;a<n;a++) v[a]=full&~(no|(p&Wm[m][a])|((wr[w][a]<wr[w][m])?L[a][w]:0));
    v[m]=1u<<w; C[m][w]=_mm256_load_si256((__m256i*)v);}
  alignas(32) unsigned short v[16]={0}; for(int a=0;a<n;a++)v[a]=(1u<<n)-1;
  return dfs(0,_mm256_load_si256((__m256i*)v));}
int main(int c,char**a){ // exhaustive: r=1, sigma(e)=0, sigma minimal under Aut(H); tau arbitrary
  ifstream f(a[1]); f>>h; for(int i=0;i<h;i++)for(int j=0;j<h;j++){f>>mul[i][j]; if(mul[i][j]==0)inv_[i]=j;}
  r=1;n=h; int part=c>2?atoi(a[2]):0,parts=c>3?atoi(a[3]):1;
  for(int m=0;m<=16;m++){alignas(32) unsigned short v[16];for(int i=0;i<16;i++)v[i]=(i>=m&&i<n)?0xffff:0;tailm[m]=_mm256_load_si256((__m256i*)v);}
  vector<vector<int>> A; vector<int> p(n); iota(p.begin(),p.end(),0);
  do{bool ok=true;for(int i=0;i<n&&ok;i++)for(int j=0;j<n&&ok;j++)ok=p[mul[i][j]]==mul[p[i]][p[j]]; if(ok)A.push_back(p);}while(next_permutation(p.begin()+1,p.end()));
  vector<int> S(n),T(n); iota(S.begin(),S.end(),0); map<u64,long,greater<u64>> hist; long reps=0,sig=0,ev=0,orb=0;
  do{ sig++; int st=0; bool mn=true; for(auto&q:A){vector<int> U(n);for(int i=0;i<n;i++)U[i]=S[q[i]]; if(U<S){mn=false;break;} st+=U==S;}
    if(!mn)continue; orb+=A.size()/st; if(reps++%parts!=part)continue; copy(S.begin(),S.end(),sg[0]); iota(T.begin(),T.end(),0);
    do{copy(T.begin(),T.end(),ta[0]);hist[count()]++;ev++;}while(next_permutation(T.begin(),T.end()));
  }while(next_permutation(S.begin()+1,S.end()));
  printf("%s aut=%zu sigmas=%ld orbitsum=%ld reps=%ld evals=%ld max:",a[1],A.size(),sig,orb,reps,ev); int k=0; for(auto&x:hist)if(k++<6)printf(" %llu:%ld",x.first,x.second); puts("");}
