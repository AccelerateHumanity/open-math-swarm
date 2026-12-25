// Annealing over preference profiles invariant under a group H acting freely on men and women.
// usage: sa table.txt r seconds seed T0 T1 steps ; n=|H|*r<=16
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64;
static u64 s[2]; static inline u64 rnd(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static double ur(){return (rnd()>>11)*0x1p-53;}
int h,r,n; int mul[16][16],inv_[16]; int mr[16][16],wr[16][16];
__m256i C[16][16], tailm[17];
struct Ent{__m256i k;u64 v;unsigned ep;int lv;}; static const int HB=14; alignas(32) static Ent H[1<<HB]; static unsigned ep=0;
#ifndef LO
#define LO 5
#define HI 12
#endif
static u64 dfs(int m,__m256i av){
  alignas(32) unsigned short v[16]; _mm256_store_si256((__m256i*)v,av);
  if(m==n-1) return __builtin_popcount(v[m]);
  if(!_mm256_testz_si256(_mm256_cmpeq_epi16(av,_mm256_setzero_si256()),tailm[m])) return 0;
  Ent*e=0; __m256i key; if(m>=LO&&m<=HI){ key=_mm256_and_si256(av,tailm[m]); alignas(32) u64 q[4]; _mm256_store_si256((__m256i*)q,key);
    u64 x=(q[0]*0x9E3779B97F4A7C15ull^q[1])*0xD6E8FEB86659FD93ull; x^=x>>32; x=(x^q[2])*0x9E3779B97F4A7C15ull; x^=x>>29; x=(x^q[3])*0xD6E8FEB86659FD93ull; e=&H[(x>>(64-HB))];
    if(e->ep==ep&&e->lv==m){__m256i d=_mm256_xor_si256(e->k,key); if(_mm256_testz_si256(d,d))return e->v;} }
  u64 c=0; for(unsigned x=v[m];x;x&=x-1) c+=dfs(m+1,_mm256_and_si256(av,C[m][__builtin_ctz(x)]));
  if(e){e->k=key;e->v=c;e->ep=ep;e->lv=m;} return c;}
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
  ep++; return dfs(0,_mm256_load_si256((__m256i*)v));}
int main(int c,char**a){ ifstream f(a[1]); f>>h; for(int i=0;i<h;i++)for(int j=0;j<h;j++){f>>mul[i][j]; if(mul[i][j]==0)inv_[i]=j;}
  r=atoi(a[2]); double sec=atof(a[3]); s[0]=atoll(a[4])*7919+12345; s[1]=99991; for(int i=0;i<50;i++)rnd();
  double T0=atof(a[5]),T1=atof(a[6]); long steps=atol(a[7]); n=h*r;
  for(int m=0;m<=16;m++){alignas(32) unsigned short v[16];for(int i=0;i<16;i++)v[i]=(i>=m&&i<n)?0xffff:0;tailm[m]=_mm256_load_si256((__m256i*)v);}
  auto t0=chrono::steady_clock::now(); u64 best=0; long ev=0,runs=0; map<u64,int,greater<u64>> fin; bool stop=false;
  while(!stop){ runs++; bool latin=rnd()%2; cc=-1; if(rnd()%2){for(;;){cc=rnd()%h;bool ok=true;for(int i=0;i<h;i++)ok&=mul[i][cc]==mul[cc][i];if(ok)break;}} 
    for(int i=0;i<r;i++){iota(sg[i],sg[i]+n,0);iota(ta[i],ta[i]+n,0);for(int k=n-1;k>0;k--){swap(sg[i][k],sg[i][rnd()%(k+1)]);swap(ta[i][k],ta[i][rnd()%(k+1)]);}}
    if(latin&&r==1)for(int k=0;k<n;k++)ta[0][k]=n-1-sg[0][k];
    u64 cur=count(),rb=cur;
    for(long t=0;t<steps;t++){ if(!(t&63)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec){stop=true;break;}
      double T=T0*pow(T1/T0,(double)t/steps); int q=rnd()%(2*r); int*p=q<r?sg[q]:ta[q-r]; int sv[16]; memcpy(sv,p,sizeof sv);
      int x=rnd()%n,y; int z=rnd()%4;
      if(z<2){ int rk=p[x]; if(rk==n-1)rk--; int u=find(p,p+n,rk)-p,v=find(p,p+n,rk+1)-p; swap(p[u],p[v]); }
      else if(z==2){do y=rnd()%n;while(y==x);swap(p[x],p[y]);}
      else {int to=rnd()%n,fr=p[x]; for(int k=0;k<n;k++){if(fr<p[k]&&p[k]<=to)p[k]--;else if(to<=p[k]&&p[k]<fr)p[k]++;}p[x]=to;}
      u64 nw=count(); ev++; if(nw>=cur||ur()<exp((log((double)nw)-log((double)cur))/T))cur=nw; else memcpy(p,sv,sizeof sv);
      if(cur>rb)rb=cur;
      if(cur>best){best=cur; build(); printf("BEST %llu n=%d |",best,n); if(best>=(n==8?268:n==12?6472:n==16?195472:1)){for(int m=0;m<n;m++){for(int w=0;w<n;w++)printf("%d ",mr[m][w]);printf("/ ");}printf("|| ");for(int m=0;m<n;m++){for(int w=0;w<n;w++)printf("%d ",wr[m][w]);printf("/ ");}} puts("");fflush(stdout);}
    } if(!stop)fin[rb]++; }
  printf("END %s r=%d best=%llu runs=%ld evals=%ld final:",a[1],r,best,runs,ev); int k=0; for(auto&x:fin){if(k++>8)break;printf(" %llux%d",x.first,x.second);} puts("");}
