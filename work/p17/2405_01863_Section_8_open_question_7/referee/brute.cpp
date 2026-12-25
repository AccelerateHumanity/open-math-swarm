// Independent referee test. (1) K_5: all colourings; K_9: all 4-regular labelled red graphs up to N(0) fixed;
// (2) K_13,K_17: random and structured regular colourings. DP over (subset, end, last colour), all x,y.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int N; U R[20],B[20],full; long long tested=0,bad=0;
static vector<U> f[2];
bool test(){ // f[c][S]= set of ends v of alternating paths from x on S with last colour c
 tested++;
 for(int v=0;v<N;v++)B[v]=full&~R[v]&~(1u<<v);
 for(int x=0;x<N;x++){
  for(int c=0;c<2;c++) fill(f[c].begin(),f[c].end(),0);
  f[0][1u<<x]=f[1][1u<<x]=1u<<x;
  for(U S=1;S<full;S++) if(S>>x&1) for(int c=0;c<2;c++){ U e=f[c][S];
    while(e){int v=__builtin_ctz(e);e&=e-1; U nb=(c?R[v]:B[v])&~S; // last colour 0=red -> next blue
      while(nb){int w=__builtin_ctz(nb);nb&=nb-1;f[1-c][S|1u<<w]|=1u<<w;}}}
  if(((f[0][full]|f[1][full])|(1u<<x))!=full){bad++;printf("BAD N=%d x=%d:",N,x);for(int v=0;v<N;v++)printf(" %x",R[v]);puts("");return false;}
 } return true;}
void setN(int n){N=n;full=(1u<<n)-1;for(int c=0;c<2;c++)f[c].assign(1u<<n,0);memset(R,0,sizeof R);}
void rec(int v){int n=(N-1)/2; if(v==N){test();return;}
 int need=n-__builtin_popcount(R[v]); if(need<0)return;
 if(v==0){for(int w=1;w<=n;w++){R[0]|=1u<<w;R[w]|=1;}rec(1);return;}
 U av=0;for(int w=v+1;w<N;w++)if(__builtin_popcount(R[w])<n)av|=1u<<w;
 for(U s=av;;s=(s-1)&av){ if(__builtin_popcount(s)==need){
   for(int w=v+1;w<N;w++)if(s>>w&1){R[v]|=1u<<w;R[w]|=1u<<v;}
   rec(v+1);
   for(int w=v+1;w<N;w++)if(s>>w&1){R[v]&=~(1u<<w);R[w]&=~(1u<<v);} }
  if(!s)break;}
}
mt19937 g(12345);
void sw(int k){while(k--){int a=g()%N,b=g()%N,c=g()%N,d=g()%N;
 if(a==b||a==c||a==d||b==c||b==d||c==d)continue;
 if((R[a]>>b&1)&&(R[c]>>d&1)&&!(R[a]>>c&1)&&!(R[b]>>d&1)){auto t=[&](int p,int q){R[p]^=1u<<q;R[q]^=1u<<p;};t(a,b);t(c,d);t(a,c);t(b,d);}}}
void structured(int type){int n=(N-1)/2;for(int i=0;i<N;i++)R[i]=0;
 auto e=[&](int a,int b){a%=N;b%=N;R[a]|=1u<<b;R[b]|=1u<<a;};
 if(type==0){for(int i=0;i<N;i++)for(int d=1;d<=n/2;d++)e(i,i+d);} // near two cliques
 else if(type==1){for(int i=0;i<N;i++)for(int d=1;d<=n/2;d++)e(i,i+2*d);}
 else { // two red K_{n} minus matching on n/2 vertices each half + hub: hub joined to n/2 in each
  for(int h=0;h<2;h++){int o=1+h*n;for(int i=0;i<n;i++)for(int j=0;j<i;j++)e(o+i,o+j);
   for(int i=0;i<n/2;i++)e(0,o+i);}
  // remaining n/2 vertices in each half need one more: match across
  for(int i=n/2;i<n;i++)e(1+i,1+n+i);
 }
 if(type>=3){ // complement
  U F=full;for(int v=0;v<N;v++)R[v]=F&~R[v]&~(1u<<v);} }
int main(int c,char**a){
 setN(5);rec(0);printf("K5 %lld bad %lld\n",tested,bad);tested=0;
 setN(9);rec(0);printf("K9 %lld bad %lld\n",tested,bad);tested=0;fflush(stdout);
 setN(13);for(int i=0;i<6000;i++){structured(i%4);for(int v=0;v<N;v++)assert(__builtin_popcount(R[v])==6);sw(i%7?g()%40:400);test();}
 printf("K13 %lld bad %lld\n",tested,bad);tested=0;fflush(stdout);
 setN(17);for(int i=0;i<150;i++){structured(i%4);sw(i%5?g()%30:600);test();}
 printf("K17 %lld bad %lld\n",tested,bad);}
