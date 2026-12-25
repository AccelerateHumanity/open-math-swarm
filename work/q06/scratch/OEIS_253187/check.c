#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
static uint64_t *A;
#define GET(i) ((A[(i)>>6]>>((i)&63))&1)
int main(int argc,char**argv){
  int k=atoi(argv[1]), m=atoi(argv[2]); ll N=atoll(argv[3]);
  A=calloc(N/64+2,8);
  // p_k(x) = ((k-2)x^2-(k-4)x)/2, x>=0 ; p_k(-y) = ((k-2)y^2+(k-4)y)/2
  for(ll x=0;;x++){ ll px=((k-2)*x*x-(k-4)*x)/2; if(px>N)break;
    for(ll y=0;;y++){ ll s=px+((k-2)*y*y+(k-4)*y)/2; if(s>N)break; A[s>>6]|=1ULL<<(s&63);} }
  // generalized m-gonal values sorted
  ll cap=4000000; ll *D=malloc(cap*8); ll nd=0;
  for(ll z=0;;z++){ ll v1=((m-2)*z*z-(m-4)*z)/2, v2=((m-2)*z*z+(m-4)*z)/2;
    if(v1>N&&v2>N)break; if(v1<=N)D[nd++]=v1; if(z>0&&v2<=N)D[nd++]=v2; }
  int cmp(const void*a,const void*b){ll x=*(ll*)a,y=*(ll*)b;return x<y?-1:x>y;}
  qsort(D,nd,8,cmp);
  int K=nd<40?nd:40; ll cap2=10000000; ll *U=malloc(cap2*8); ll nu=0;
  for(ll n=0;n<=N;n++){ int ok=0; for(int j=0;j<K&&D[j]<=n;j++){ if(GET(n-D[j])){ok=1;break;} }
    if(!ok){ if(nu>=cap2){fprintf(stderr,"overflow\n");return 1;} U[nu++]=n; } }
  ll first=nu;
  for(ll j=K;j<nd&&nu>0;j++){ ll w=0; for(ll i=0;i<nu;i++){ ll n=U[i]; if(n>=D[j]&&GET(n-D[j])) continue; U[w++]=n;} nu=w; }
  printf("k=%d m=%d N=%lld after40=%lld exceptions=%lld",k,m,N,first,nu);
  for(ll i=0;i<nu&&i<20;i++)printf(" %lld",U[i]); printf("\n");
  return 0;}
