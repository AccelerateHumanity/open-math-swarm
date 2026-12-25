// For each T (diam d, D=max(d,3)): which vertices w have (a) diam(T-w)<=D, (b) N_k(w)>=C(n-D,k-D) for all k.
// Rules: 0 some w has a&b; 1 all min-outdeg; 2 some min-outdeg; 3 all w with outecc=max; 4 some; 5 all min outdeg among outecc max; 6 some of these; 7 all diametral w w/ max #far
#include <bits/stdc++.h>
using namespace std; typedef long long ll;typedef unsigned U;
int n;U o[16],in_[16];int dd[16][16];
int bfs(U R,int s,int*ds){U S=1u<<s,f=S;int k=0;if(ds)ds[s]=0;while(S!=R){U g=0;while(f){int u=__builtin_ctz(f);f&=f-1;g|=o[u];}f=g&~S&R;if(!f)return 99;k++;S|=f;if(ds)for(U t=f;t;t&=t-1)ds[__builtin_ctz(t)]=k;}return k;}
int main(int c,char**v){n=atoi(v[1]);ll N=c>2?atoll(v[2]):0;double bias=c>3?atof(v[3]):.5;mt19937_64 g(5);U F=(1u<<n)-1;vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});
 int M=P.size();vector<int>sets;for(int k=3;k<=n;k++)for(U S=0;S<=F;S++)if(__builtin_popcount(S)==k)sets.push_back(S);
 ll C[20][20]={{0}};for(int i=0;i<20;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
 vector<char> st(F+1);ll tot[20]={0},f[20][8][3]={{{0}}};ll mainv=0;
 for(ll x=0;x<(N?N:1LL<<M);x++){memset(o,0,sizeof o);for(int i=0;i<n;i++)o[i]|=1u<<((i+1)%n);double bb=bias; if(bias<0)bb=(g()%50+5)/100.;
  for(int b=0;b<M;b++){auto[i,j]=P[b];bool h=N?(g()%100000<bb*100000):(x>>b&1);if(h)o[i]|=1u<<j;else o[j]|=1u<<i;}
  int e[16],d=0;for(int i=0;i<n;i++)d=max(d,e[i]=bfs(F,i,dd[i]));int D=max(d,3);tot[d]++;
  int s[17][16]={{0}},Nk[17]={0};
  for(int S:sets){int k=__builtin_popcount(S);char r=0;
   if(k==3){r=1;for(U a=S;a;a&=a-1)if(__builtin_popcount(o[__builtin_ctz(a)]&S)!=1)r=0;}
   else for(U a=S;a;a&=a-1){int w=__builtin_ctz(a);int T=S&~(1<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}
   st[S]=r;if(r){Nk[k]++;for(U a=S;a;a&=a-1)s[k][__builtin_ctz(a)]++;}}
  for(int k=max(3,D-1);k<=n;k++)if(Nk[k]<C[n-D+1][k-D+1]){mainv++;printf("MAIN VIOLATION n=%d d=%d k=%d N=%d:",n,d,k,Nk[k]);for(int i=0;i<n;i++)printf(" %x",o[i]);puts("");}
  bool A[16],B[16];for(int w=0;w<n;w++){A[w]=1;for(int q=0;q<n&&A[w];q++)if(q!=w&&bfs(F&~(1u<<w),q,0)>D)A[w]=0;B[w]=1;for(int k=D;k<=n;k++)if(s[k][w]<C[n-D][k-D])B[w]=0;}
  int mo=99,mo2=99,mf=0;for(int w=0;w<n;w++){int q=__builtin_popcount(o[w]);mo=min(mo,q);if(e[w]==d){mo2=min(mo2,q);int t=0;for(int z=0;z<n;z++)t+=dd[w][z]==d;mf=max(mf,t);}}
  for(int z=0;z<3;z++){auto ok=[&](int w){return z==0?A[w]&&B[w]:z==1?A[w]:B[w];};
   bool any=0,a1=1,s2=0,a3=1,s4=0,a5=1,s6=0,a7=1;
   for(int w=0;w<n;w++){bool q=ok(w);int od=__builtin_popcount(o[w]);any|=q;if(od==mo){a1&=q;s2|=q;}if(e[w]==d){a3&=q;s4|=q;if(od==mo2){a5&=q;s6|=q;}int t=0;for(int y=0;y<n;y++)t+=dd[w][y]==d;if(t==mf)a7&=q;}}
   bool r[8]={any,a1,s2,a3,s4,a5,s6,a7};for(int i=0;i<8;i++)f[d][i][z]+=!r[i];}
 }
 for(int d=2;d<n;d++)if(tot[d]){printf("n=%d d=%d tot=%lld | fail(a&b,a,b) per rule:",n,d,tot[d]);for(int i=0;i<8;i++)printf("  [%lld %lld %lld]",f[d][i][0],f[d][i][1],f[d][i][2]);puts("");}
}
