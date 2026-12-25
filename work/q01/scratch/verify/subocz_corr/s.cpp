// independent exhaustive search: zero-sum-free k-subset of C_d1 x...x C_dr ?   usage: s k d1 .. dr
// differs from the claim's program: superadditive closure of F, lambda filter, dynamic (max gain) branching.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <numeric>
#include <functional>
using namespace std; typedef unsigned __int128 W; typedef unsigned long long L;
int n,K,r,D[8],st[8]; W one=1; int F[40]; L nodes; int pick[40]; int neg[128],add_[128][128];
struct C{W hi,lo;int a,b;}; vector<C> tr[128];
static inline int pc(W x){return __builtin_popcountll((L)x)+__builtin_popcountll((L)(x>>64));}
static inline int low(W x){return (L)x?__builtin_ctzll((L)x):64+__builtin_ctzll((L)(x>>64));}
static inline W shift(W s,int x){for(auto&c:tr[x])s=((s&c.lo)<<c.a)|((s&c.hi)>>c.b);return s;}
vector<vector<int>> A;
bool go(int d,W S,W N,W cand,bool sym){
  nodes++; int q=K-d; if(!q)return true; int base=pc(S)-1;
  if(base+F[q]>n-1)return false;
  if(q==1){if(!cand)return false;pick[d]=low(cand);return true;}
  if(q==2&&!sym){while(cand){int x=low(cand);cand&=cand-1;W k=cand&~(N|shift(N,neg[x]));if(k){pick[d]=x;pick[d+1]=low(k);return true;}}return false;}
  // drop x whose addition already violates the counting bound; record gain
  int ord[128],g[128],m=0; W c=cand,c2=0;
  while(c){int x=low(c);c&=c-1;int l=pc(shift(S,x)&~S);if(base+l+F[q-1]>n-1)continue;g[x]=l;ord[m++]=x;c2|=one<<x;}
  cand=c2; if(m<q)return false; if(q==1){pick[d]=ord[0];return true;}
  vector<vector<int>*> H; int uf[128];
  if(sym){ for(auto&a:A){bool ok=true;for(int i=0;i<d&&ok;i++)ok=a[pick[i]]==pick[i];
      for(int i=0;i<m&&ok;i++)ok=cand>>a[ord[i]]&1; if(ok)H.push_back(&a);} 
    if(H.size()<=1)sym=false; else{iota(uf,uf+n,0);function<int(int)> f=[&](int x){return uf[x]==x?x:uf[x]=f(uf[x]);};
      for(auto a:H)for(int i=0;i<m;i++){int u=f(ord[i]),v=f((*a)[ord[i]]);if(u!=v)uf[max(u,v)]=min(u,v);} for(int i=0;i<n;i++)uf[i]=f(i);} }
  int osz[128]={0}; if(sym)for(int i=0;i<m;i++)osz[uf[ord[i]]]++;
  stable_sort(ord,ord+m,[&](int x,int y){ if(sym&&osz[uf[x]]!=osz[uf[y]])return osz[uf[x]]>osz[uf[y]]; return g[x]>g[y];});
  int left=m;
  for(int i=0;i<m;i++){int x=ord[i]; if(!(cand>>x&1))continue; if(left<q)return false;
    if(sym)x=uf[x];
    pick[d]=x; W T=S|shift(S,x),M=N|shift(N,neg[x]),keep=cand&~(one<<x)&~M;
    if(go(d+1,T,M,keep,sym))return true;
    if(sym){for(int j=0;j<m;j++)if(uf[ord[j]]==x)cand&=~(one<<ord[j]);left=pc(cand);} else {cand&=~(one<<x);left--;}
  } return false;}
int main(int c,char**v){K=atoi(v[1]);r=c-2;n=1;for(int i=0;i<r;i++){D[i]=atoi(v[2+i]);st[i]=n;n*=D[i];}
  int f0[8]={0,1,3,5,8,13,19,24};for(int i=0;i<40;i++){F[i]=i<8?f0[i]:0;if(i>7)for(int a=1;a<i;a++)F[i]=max(F[i],F[a]+F[i-a]);}
  auto dg=[&](int x,int i){return x/st[i]%D[i];};
  for(int x=0;x<n;x++)for(int y=0;y<n;y++){int z=0;for(int i=0;i<r;i++)z+=(dg(x,i)+dg(y,i))%D[i]*st[i];add_[x][y]=z;if(!z)neg[x]=y;}
  for(int x=0;x<n;x++)for(int i=0;i<r;i++){int t=dg(x,i);if(!t)continue;C k;k.lo=k.hi=0;k.a=t*st[i];k.b=(D[i]-t)*st[i];for(int y=0;y<n;y++)(dg(y,i)+t<D[i]?k.lo:k.hi)|=one<<y;tr[x].push_back(k);}
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(shift(one<<y,x)!=one<<add_[x][y])abort();
  // automorphisms: change one or two generator images arbitrarily (any verified list of automorphisms is sound)
  auto mul=[&](int k,int x){int z=0;while(k--)z=add_[z][x];return z;};
  vector<vector<int>> ok(r);for(int i=0;i<r;i++)for(int x=1;x<n;x++)if(!mul(D[i],x))ok[i].push_back(x);
  auto tryA=[&](vector<int> im){vector<int> p(n);W s=0;for(int x=0;x<n;x++){int z=0;for(int i=0;i<r;i++)for(int j=dg(x,i);j--;)z=add_[z][im[i]];p[x]=z;s|=one<<z;}if(pc(s)==n)A.push_back(p);};
  vector<int> id(st,st+r);tryA(id);
  for(int i=0;i<r;i++)for(int x:ok[i]){auto im=id;im[i]=x;if(x!=id[i])tryA(im);}
  if(r==2||r==3)for(int i=0;i<r;i++)for(int j=0;j<i;j++)for(int x:ok[i])for(int y:ok[j]){if(x==id[i]||y==id[j])continue;auto im=id;im[i]=x;im[j]=y;tryA(im);}
  if(r>3)for(int i=0;i<r;i++)for(int j=0;j<i;j++)if(D[i]==D[j]){auto im=id;swap(im[i],im[j]);tryA(im);}
  W all=0;for(int x=1;x<n;x++)all|=one<<x;
  bool z=go(0,one,one,all,true); printf("%s nodes=%llu aut=%zu",z?"FOUND":"none",nodes,A.size());
  if(z){printf(" :");for(int i=0;i<K;i++)printf(" %d",pick[i]);}puts("");}
