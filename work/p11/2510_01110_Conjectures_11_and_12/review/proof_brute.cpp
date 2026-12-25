// n=4,6,8: enumerate ALL graphs on [n]; for each weakly decreasing degree sequence record which perfect
// matchings it realizes. Then compare N<=M (by definition) with the rank criterion and with switch reachability.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef bitset<105> B;
int n; vector<vector<int>> P;
void gen(vector<int>&m){int a=0;while(a<n&&m[a]>=0)a++; if(a==n){P.push_back(m);return;}
 for(int b=a+1;b<n;b++)if(m[b]<0){m[a]=b;m[b]=a;gen(m);m[a]=m[b]=-1;}}
int main(){for(int nn:{4,6,8}){n=nn;P.clear();vector<int>m0(n,-1);gen(m0);int K=P.size();
 int id[8][8],e=0;vector<U>dg;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){id[a][b]=id[b][a]=e++;dg.push_back((1ULL<<(4*a))|(1ULL<<(4*b)));}
 vector<unsigned>mask(K,0);for(int t=0;t<K;t++)for(int a=0;a<n;a++)mask[t]|=1u<<id[a][P[t][a]];
 int lo=e/2,hi=e-lo;vector<U>L(1<<lo,0),H(1<<hi,0);
 for(int s=1;s<1<<lo;s++){int b=__builtin_ctz(s);L[s]=L[s&(s-1)]+dg[b];}
 for(int s=1;s<1<<hi;s++){int b=__builtin_ctz(s);H[s]=H[s&(s-1)]+dg[lo+b];}
 unordered_map<U,B>R;long long cnt=0;
 for(U h=0;h<H.size();h++)for(U l=0;l<L.size();l++){U d=H[h]+L[l];bool ok=((d>>(4*(n-1)))&15)>=1;
  for(int i=0;ok&&i+1<n;i++)ok=((d>>(4*i))&15)>=((d>>(4*i+4))&15);
  if(!ok)continue;cnt++;unsigned g=(h<<lo)|l;B x;for(int t=0;t<K;t++)if((g&mask[t])==mask[t])x[t]=1;if(x.any())R[d]|=x;}
 vector<vector<char>>pre(K,vector<char>(K,1)),rch(K,vector<char>(K,0));
 for(auto&kv:R)for(int M=0;M<K;M++)if(kv.second[M])for(int N=0;N<K;N++)if(!kv.second[N])pre[N][M]=0;
 auto rk=[&](int t,int i,int j){int c=0;for(int x=0;x<i;x++)c+=P[t][x]<j;return c;};
 map<vector<int>,int>ix;for(int t=0;t<K;t++)ix[P[t]]=t;
 for(int M=0;M<K;M++){vector<int>st{M};rch[M][M]=1;while(st.size()){int c=st.back();st.pop_back();auto&m=P[c];
   for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a<b&&m[a]<m[b]&&m[a]!=b&&a!=m[b]){auto q=m;int p=m[a],s=m[b];q[a]=s;q[s]=a;q[b]=p;q[p]=b;int t=ix.at(q);if(!rch[t][M]){rch[t][M]=1;st.push_back(t);}}}}
 long long rel=0,b1=0,b2=0,anti=0;
 for(int N=0;N<K;N++)for(int M=0;M<K;M++){bool r=1;for(int i=0;i<=n&&r;i++)for(int j=0;j<=n&&r;j++)r=rk(N,i,j)<=rk(M,i,j);
  rel+=pre[N][M];b1+=(r!=(bool)pre[N][M]);b2+=(rch[N][M]!=pre[N][M]);anti+=(N!=M&&pre[N][M]&&pre[M][N]);}
 printf("n=%d matchings=%d monotone graphs=%lld sequences=%zu relations=%lld mismatch(rank)=%lld mismatch(switch)=%lld antisymmetry failures=%lld\n",n,K,cnt,R.size(),rel,b1,b2,anti);fflush(stdout);}}
