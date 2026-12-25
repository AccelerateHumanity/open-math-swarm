// Statistics on local statements: N_k(v)=#strong k-sets containing v, by (outecc,inecc) and by diameter;
// and number of T (diam d) for which no vertex w has T-w strong with diam<=max(d,3).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n,F;int o[16];
int diam(int U,int*ec=0){int d=0;for(int s=0;s<n;s++)if(U>>s&1){int R=1<<s,f=R,k=0;while(R!=U){int g=0;while(f){int u=__builtin_ctz(f);f&=f-1;g|=o[u];}f=g&~R&U;if(!f)return 99;R|=f;k++;}d=max(d,k);if(ec)ec[s]=k;}return d;}
int main(int c,char**v){n=atoi(v[1]);F=1<<n;vector<pair<int,int>>P;
 for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1))P.push_back({i,j});
 int M=P.size();vector<int>sets;for(int k=3;k<=n;k++)for(int S=0;S<F;S++)if(__builtin_popcount(S)==k)sets.push_back(S);
 static int mv[16][16],mab[16][16][16];memset(mv,63,sizeof mv);memset(mab,63,sizeof mab);ll nodel[16]={0},tot[16]={0};
 vector<char> st(F);
 for(ll x=0;x<(1LL<<M);x++){memset(o,0,sizeof o);for(int i=0;i<n;i++)o[i]|=1<<((i+1)%n);
  for(int b=0;b<M;b++){auto[i,j]=P[b];if(x>>b&1)o[i]|=1<<j;else o[j]|=1<<i;}
  int oe[16],ie[16];int d=diam(F-1,oe);
  {int sv[16];memcpy(sv,o,sizeof o);for(int i=0;i<n;i++)o[i]=(F-1)&~sv[i]&~(1<<i);diam(F-1,ie);memcpy(o,sv,sizeof o);}
  int s[17][16]={{0}};
  for(int S:sets){int k=__builtin_popcount(S);char r=0;
   if(k==3){int a=S;r=1;while(a){int w=__builtin_ctz(a);a&=a-1;if(__builtin_popcount(o[w]&S)!=1)r=0;}}
   else{int a=S;while(a){int w=__builtin_ctz(a);a&=a-1;int T=S&~(1<<w);if(st[T]&&(o[w]&T)&&(T&~o[w])){r=1;break;}}}
   st[S]=r;if(r){int a=S;while(a){s[k][__builtin_ctz(a)]++;a&=a-1;}}}
  tot[d]++;bool ok=0;for(int w=0;w<n&&!ok;w++)if(diam((F-1)&~(1<<w))<=max(d,3))ok=1;if(!ok)nodel[d]++;
  for(int w=0;w<n;w++)for(int k=3;k<=n;k++){mv[d][k]=min(mv[d][k],s[k][w]);mab[oe[w]][ie[w]][k]=min(mab[oe[w]][ie[w]][k],s[k][w]);}
 }
 for(int d=2;d<n;d++){printf("n=%d d=%d nodel=%lld/%lld minN_k(v), k=3..:",n,d,nodel[d],tot[d]);for(int k=3;k<=n;k++)printf(" %d",mv[d][k]);puts("");}
 for(int a=1;a<n;a++)for(int b=1;b<n;b++)if(mab[a][b][3]<1e6){printf("  out%d in%d:",a,b);for(int k=3;k<=n;k++)printf(" %d",mab[a][b][k]);puts("");}
}
