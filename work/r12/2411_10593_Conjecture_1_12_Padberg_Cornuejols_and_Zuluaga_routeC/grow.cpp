// Reduced +-1 matrices B (n x r) with every k-minor in {0,+-2^(k-1)}, grown from the 4x3 / 3x4 seeds by adding rows/columns.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned> B; // rows as bitmasks (bit=1 -> -1)
struct X{int n,r;B b;bool operator<(const X&o)const{return tie(n,r,b)<tie(o.n,o.r,o.b);}};
static X tr(const X&x){X y{x.r,x.n,B(x.r,0)};for(int i=0;i<x.n;i++)for(int j=0;j<x.r;j++)if(x.b[i]>>j&1)y.b[j]|=1u<<i;return y;}
struct Can{int n,r,N;vector<unsigned>adj;vector<unsigned>best;bool have;
 void refine(vector<int>&c){while(1){vector<vector<int>>k(N);for(int v=0;v<N;v++){vector<int>q;for(int w=0;w<N;w++)if(adj[v]>>w&1)q.push_back(c[w]);sort(q.begin(),q.end());k[v].push_back(c[v]);k[v].insert(k[v].end(),q.begin(),q.end());}
   auto s=k;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());size_t old=set<int>(c.begin(),c.end()).size();for(int v=0;v<N;v++)c[v]=lower_bound(s.begin(),s.end(),k[v])-s.begin();if(s.size()==old)return;}}
 void rec(vector<int>c){refine(c);vector<int>cnt(N,0);for(int x:c)cnt[x]++;int t=-1;for(int i=0;i<N;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){vector<int>pos(N);for(int v=0;v<N;v++)pos[c[v]]=v;B b(n,0);for(int i=0;i<n;i++)for(int j=0;j<r;j++)if(adj[pos[i]]>>pos[n+j]&1)b[i]|=1u<<j;if(!have||b<best){best=b;have=true;}return;}
  for(int v=0;v<N;v++)if(c[v]==t){auto d=c;for(auto&x:d)x=2*x+1;d[v]--;rec(d);}}
 X run(const X&x){n=x.n;r=x.r;N=n+r;have=false;
  // choose base pairs with extremal invariant after switching
  vector<array<int,2>>c;vector<vector<int>>inv;
  for(int i=0;i<n;i++)for(int j=0;j<r;j++){B b=sw(x,i,j);vector<int>v;for(auto q:b)v.push_back(__builtin_popcount(q));sort(v.begin(),v.end());vector<int>w;for(int l=0;l<r;l++){int s=0;for(auto q:b)s+=q>>l&1;w.push_back(s);}sort(w.begin(),w.end());v.insert(v.end(),w.begin(),w.end());c.push_back({i,j});inv.push_back(v);}
  auto m=*min_element(inv.begin(),inv.end());
  for(size_t k=0;k<c.size();k++)if(inv[k]==m){B b=sw(x,c[k][0],c[k][1]);adj.assign(N,0);for(int i=0;i<n;i++)for(int j=0;j<r;j++)if(b[i]>>j&1){adj[i]|=1u<<(n+j);adj[n+j]|=1u<<i;}
    vector<int>col(N);for(int i=0;i<N;i++)col[i]=i<n?1:3;col[c[k][0]]=0;col[n+c[k][1]]=2;rec(col);}
  return X{n,r,best};}
 static B sw(const X&x,int i,int j){B b=x.b;for(auto&q:b)q^=x.b[i];unsigned full=(1u<<x.r)-1;for(auto&q:b)if(q>>j&1)q^=full;return b;}};
static vector<int>subs[14][14];
// scaled minors m/2^(k-1): new = (sum)/2 for k>=2
static void addrow(vector<int8_t>&mm,int r,int i,unsigned v,bool&ok){ok=true;
 for(int S=0;S<(1<<i)&&ok;S++){int k=__builtin_popcount(S)+1;if(k>r)continue;int8_t*p=&mm[(size_t)S<<r],*q=&mm[(size_t)(S|1<<i)<<r];
  for(int T:subs[r][k]){int d=0,sg=1;for(int U=T;U;U&=U-1){int b=U&-U;d+=((v&b)?-sg:sg)*p[T^b];sg=-sg;}
   if(k>=2){if(d&1){fprintf(stderr,"parity\n");exit(1);}d/=2;}if(d>1||d<-1){ok=false;break;}q[T]=d;}}}
int main(int c,char**a){int mx=atoi(a[1]);for(int n=1;n<14;n++)for(int T=0;T<(1<<n);T++)subs[n][__builtin_popcount(T)].push_back(T);
 set<X>cur;Can C;X F{4,3,{0,1,2,4}};cur.insert(C.run(F));cur.insert(C.run(tr(F)));
 ofstream f("/root/lab/tmp/pcz/B.txt");
 for(int sz=7;sz<=mx;sz++){map<pair<int,int>,int>h,mxl;set<X>nx;
  for(auto&x:cur){h[{x.n,x.r}]++;int ext=0,rext=0;string info;
   for(int t=0;t<2;t++){X y=t?tr(x):x;vector<int8_t>mm((size_t)1<<(y.n+1+y.r),0);mm[0]=1;bool ok;for(int i=0;i<y.n;i++){addrow(mm,y.r,i,y.b[i],ok);if(!ok){puts("bad");return 1;}}
     unsigned full=(1u<<y.r)-1;for(unsigned v=0;v<=full/2;v++){bool dup=false;for(auto q:y.b)if(q==v||q==(full^v))dup=true;if(dup)continue;addrow(mm,y.r,y.n,v,ok);if(!ok)continue;ext++;if(!t)rext++;if(sz<mx){X z=y;z.n++;z.b.push_back(v);nx.insert(C.run(t?tr(z):z));}}}
   if(!rext)mxl[{x.n,x.r}]++;
   f<<x.n<<" "<<x.r<<" "<<rext;for(auto q:x.b)f<<" "<<q;f<<"\n";}
  printf("size %d:",sz);for(auto&p:h)printf(" (%d,%d):%d[max %d]",p.first.first,p.first.second,p.second,mxl[p.first]);puts("");fflush(stdout);cur=nx;}
}
