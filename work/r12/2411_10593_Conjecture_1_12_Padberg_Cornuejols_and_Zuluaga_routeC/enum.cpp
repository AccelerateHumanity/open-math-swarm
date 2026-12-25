// Exhaustive generation of almost TU matrices (up to row/col perms, scalings) by reverse pivoting,
// and search for signed cyclic orders H with H A^{-1} TU.
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> M;
static int8_t mn[1<<20]; // minors index S<<n|T, for up to n=10
static vector<vector<int>> byc[11];
static vector<int> subs[11][11]; //subs[n][k]
// add row r (index i) with rows 0..i-1 present; compute minors with new row; return false if some |minor|>1
// skipfull: order n minor is allowed to be anything
static bool addrow(int8_t*mm,int n,int i,const int*r,bool skipfull){
  for(int S=0;S<(1<<i);S++){int k=__builtin_popcount(S)+1; if(k>n)continue; if(skipfull&&k==n)continue;
    int8_t*p=mm+((size_t)S<<n),*q=mm+((size_t)(S|1<<i)<<n);
    for(int T:subs[n][k]){int d=0,s=(k&1)?1:-1; // sign (-1)^(k-1+pos)
      int U=T,sg=s; while(U){int b=U&-U;int j=__builtin_ctz(b); if(r[j])d+=sg*r[j]*p[T^b]; sg=-sg;U^=b;}
      if(d>1||d<-1)return false; q[T]=d;}}
  return true;}
static bool almostTU(const M&A){int n=A.size();mn[0]=1;for(int i=0;i<n;i++)if(!addrow(mn,n,i,A[i].data(),true))return false;return true;}
// inverse*2 via Gauss with doubles
static bool inv2(const M&A,M&B){int n=A.size();vector<vector<double>>a(n,vector<double>(2*n,0));for(int i=0;i<n;i++){for(int j=0;j<n;j++)a[i][j]=A[i][j];a[i][n+i]=1;}
 for(int c=0;c<n;c++){int p=c;for(int i=c;i<n;i++)if(fabs(a[i][c])>fabs(a[p][c]))p=i;if(fabs(a[p][c])<1e-9)return false;swap(a[p],a[c]);double x=a[c][c];for(auto&y:a[c])y/=x;for(int i=0;i<n;i++)if(i!=c&&a[i][c]!=0){double f=a[i][c];for(int j=0;j<2*n;j++)a[i][j]-=f*a[c][j];}}
 B.assign(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++)B[i][j]=(int)lround(2*a[i][n+j]);return true;}
// canonical form of binary support by individualisation-refinement
struct Can{int n;vector<int>adj;vector<vector<char>>best;vector<int> bestbits;bool have=false;
 void refine(vector<int>&c){int N=2*n;while(1){vector<vector<int>>k(N);for(int v=0;v<N;v++){vector<int>q;for(int w=0;w<N;w++)if(adj[v]>>w&1)q.push_back(c[w]);sort(q.begin(),q.end());k[v].push_back(c[v]);k[v].insert(k[v].end(),q.begin(),q.end());}
   auto s=k;sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());int old=set<int>(c.begin(),c.end()).size();for(int v=0;v<N;v++)c[v]=lower_bound(s.begin(),s.end(),k[v])-s.begin();if((int)s.size()==old)return;}}
 void rec(vector<int>c){refine(c);int N=2*n;vector<int>cnt(N,0);for(int x:c)cnt[x]++;int t=-1;for(int i=0;i<N;i++)if(cnt[i]>1){t=i;break;}
  if(t<0){vector<int>pos(N);for(int v=0;v<N;v++)pos[c[v]]=v;vector<int>b(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(adj[pos[i]]>>pos[n+j]&1)b[i]|=1<<j;if(!have||b<bestbits){bestbits=b;have=true;}return;}
  // twins: if all vertices of class have same neighbourhood take one only
  set<int>seen;for(int v=0;v<N;v++)if(c[v]==t){if(!seen.insert(adj[v]).second)continue;auto d=c;for(auto&x:d)x=2*x+1;d[v]--;rec(d);}}
 vector<int> run(const vector<int>&rows){n=rows.size();adj.assign(2*n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(rows[i]>>j&1){adj[i]|=1<<(n+j);adj[n+j]|=1<<i;}
  vector<int>c(2*n);for(int i=0;i<n;i++){c[i]=0;c[n+i]=1;}have=false;rec(c);return bestbits;}};
static vector<int> supp(const M&A){vector<int>r;for(auto&x:A){int b=0;for(size_t j=0;j<x.size();j++)if(x[j])b|=1<<j;r.push_back(b);}return r;}
// cyclic order search
struct Ord{int n;M B;vector<int8_t> mm;long long cnt=0,limit;int used=0;vector<int>ord,sg;vector<int>sol,ssg;long long nodes=0;
 void rec(int k){if(limit&&cnt>=limit)return;nodes++;int last=ord.back(),ls=sg.back();int r[12];
  if(k==n){for(int j=0;j<n;j++)r[j]=(-sg[0]*B[ord[0]][j]-ls*B[last][j])/2; if(addrow(mm.data(),n,n-1,r,false)){cnt++;if(sol.empty()){sol=ord;ssg=sg;}}return;}
  for(int v=0;v<n;v++)if(!(used>>v&1))for(int s=-1;s<=1;s+=2){for(int j=0;j<n;j++)r[j]=(s*B[v][j]-ls*B[last][j])/2;
    if(addrow(mm.data(),n,k-1,r,false)){used|=1<<v;ord.push_back(v);sg.push_back(s);rec(k+1);ord.pop_back();sg.pop_back();used&=~(1<<v);}}}
 long long run(const M&A,long long lim){n=A.size();limit=lim;if(!inv2(A,B))return -1;mm.assign((size_t)1<<(2*n),0);mm[0]=1;cnt=0;used=1;ord={0};sg={1};sol.clear();rec(1);return cnt;}};
static void init(){for(int n=1;n<=10;n++)for(int T=0;T<(1<<n);T++)subs[n][__builtin_popcount(T)].push_back(T);}
template<class F> void extend(const M&B,F f){int n=B.size();
 vector<vector<int>>us,ys,vs,zs;
 for(int y=0;y<(1<<n);y++){vector<int>u(n,0),yy(n),v(n,0);for(int i=0;i<n;i++)yy[i]=(y>>i&1)?1:-1;bool ok=true,ok2=true;
  for(int j=0;j<n;j++){for(int i=0;i<n;i++){u[j]+=yy[i]*B[i][j];v[j]+=B[j][i]*yy[i];}if(abs(u[j])>2)ok=false;if(abs(v[j])>2)ok2=false;u[j]/=2;v[j]/=2;}
  if(ok){us.push_back(u);ys.push_back(yy);}if(ok2){vs.push_back(v);zs.push_back(yy);}}
 // A^{-1} corner 1+u B^{-1} v = +-1/2 ; u B^{-1} v = y.v/2
 for(size_t a=0;a<us.size();a++){if(ys[a][0]<0)continue;for(size_t b=0;b<vs.size();b++){int c=0;for(int i=0;i<n;i++)c+=ys[a][i]*vs[b][i];if(c!=-1&&c!=-3)continue;
  M A(n+1,vector<int>(n+1));A[0][0]=1;bool ok=true;for(int j=0;j<n;j++){A[0][j+1]=us[a][j];A[j+1][0]=vs[b][j];}
  for(int i=0;i<n&&ok;i++)for(int j=0;j<n;j++){int x=B[i][j]+vs[b][i]*us[a][j];if(x>1||x<-1){ok=false;break;}A[i+1][j+1]=x;}
  if(ok)f(A);}}}
int main(int c,char**v){init();int nmax=atoi(v[1]);long long lim=c>2?atoll(v[2]):0;
 vector<M> cur={{{1,1},{1,-1}}};
 for(int n=2;n<=nmax;n++){ if(n>2){map<vector<int>,M>next;unordered_set<string>raw;Can C;for(auto&B:cur)extend(B,[&](const M&A){auto s=supp(A);auto t=s;sort(t.begin(),t.end());string k((char*)t.data(),t.size()*4);if(!raw.insert(k).second)return;if(!almostTU(A))return;auto cf=C.run(s);next.emplace(cf,A);});
    cur.clear();for(auto&p:next)cur.push_back(p.second);}
  long long mi=1e18,bad=0,nm=0;map<long long,int>h;for(auto&A:cur){Ord o;long long k=o.run(A,lim);h[k]++;nm=max(nm,o.nodes);if(k<=0){bad++;printf("BAD n=%d\n",n);for(auto&r:A){for(int x:r)printf("%d ",x);puts("");}}mi=min(mi,k);}
  printf("n=%d classes=%zu bad=%lld mincount=%lld maxnodes=%lld\n",n,cur.size(),bad,mi,nm);int q=0;for(auto&p:h){if(q++<8)printf(" %lld:%d",p.first,p.second);}puts("");fflush(stdout);
  ofstream f("/root/lab/tmp/pcz/cls"+to_string(n)+".txt");for(auto&A:cur){for(auto&r:A)for(int x:r)f<<x<<" ";f<<"\n";}}
}
