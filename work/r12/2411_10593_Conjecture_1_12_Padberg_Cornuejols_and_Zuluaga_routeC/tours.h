#include <bits/stdc++.h>
using namespace std;
struct Bm{int n,r;vector<unsigned>b;int ext;};
static vector<int> SB[16][16];
static void initS(){for(int n=1;n<14;n++)for(int T=0;T<(1<<n);T++)SB[n][__builtin_popcount(T)].push_back(T);}
static vector<Bm> readB(const char*f){vector<Bm>o;ifstream i(f);string l;while(getline(i,l)){istringstream s(l);Bm x;s>>x.n>>x.r>>x.ext;unsigned v;while(s>>v)x.b.push_back(v);if((int)x.b.size()==x.n)o.push_back(x);}return o;}
static bool addT(vector<int8_t>&mm,int r,int i,const int*w){if(mm.size()<((size_t)1<<(i+1+r)))mm.resize((size_t)1<<(i+1+r));
 for(int S=0;S<(1<<i);S++){int k=__builtin_popcount(S)+1;if(k>r)continue;int8_t*p=&mm[(size_t)S<<r],*q=&mm[(size_t)(S|1<<i)<<r];
  for(int T:SB[r][k]){int d=0,sg=1;for(int U=T;U;U&=U-1){int b=__builtin_ctz(U);if(w[b])d+=sg*w[b]*p[T^(1<<b)];sg=-sg;}if(d>1||d<-1)return false;q[T]=d;}}return true;}
// tours: sequences u_1..u_r of sign vectors, consecutive ones differ in one column, u_{r+1}=-u_1, with C u U regular.
struct Tours{int n,r;vector<unsigned>b;double inv[12][12];vector<int8_t>mm;int base;unsigned full;
 map<unsigned,array<int,12>>good; // by normalised state
 unsigned nrm(unsigned v){return (v&1)?full^v:v;}
 bool coord(unsigned v,array<int,12>&w){for(int j=0;j<r;j++){double s=0;for(int i=0;i<r;i++)s+=((v>>i&1)?-1:1)*inv[i][j];int q=lround(s);if(fabs(s-q)>1e-6||abs(q)>1)return false;w[j]=q;}return true;}
 set<unsigned>inC;
 bool init(const Bm&x){n=x.n;r=x.r;b=x.b;full=(1u<<r)-1;good.clear();inC.clear();for(auto q:b)inC.insert(nrm(q));
  vector<int>B;vector<vector<double>>e;vector<int>piv;
  for(int i=0;i<n&&(int)B.size()<r;i++){vector<double>v(r);for(int j=0;j<r;j++)v[j]=(b[i]>>j&1)?-1:1;for(size_t k=0;k<e.size();k++){double f=v[piv[k]];for(int j=0;j<r;j++)v[j]-=f*e[k][j];}
   int p=-1;for(int j=0;j<r;j++)if(fabs(v[j])>1e-7&&(p<0||fabs(v[j])>fabs(v[p])))p=j;if(p<0)continue;double f=v[p];for(auto&y:v)y/=f;e.push_back(v);piv.push_back(p);B.push_back(i);}
  if((int)B.size()<r)return false;
  double a[12][24];for(int i=0;i<r;i++)for(int j=0;j<r;j++){a[i][j]=(b[B[i]]>>j&1)?-1:1;a[i][r+j]=i==j;}
  for(int c=0;c<r;c++){int p=c;for(int i=c;i<r;i++)if(fabs(a[i][c])>fabs(a[p][c]))p=i;for(int j=0;j<2*r;j++)swap(a[p][j],a[c][j]);double f=a[c][c];for(int j=0;j<2*r;j++)a[c][j]/=f;for(int i=0;i<r;i++)if(i!=c){double g=a[i][c];for(int j=0;j<2*r;j++)a[i][j]-=g*a[c][j];}}
  for(int i=0;i<r;i++)for(int j=0;j<r;j++)inv[i][j]=a[i][r+j];
  mm.assign((size_t)1<<(n+r+r),0);mm[0]=1;base=0;for(int i=0;i<n;i++){if(find(B.begin(),B.end(),i)!=B.end())continue;array<int,12>w;if(!coord(b[i],w)||!addT(mm,r,base,w.data()))return false;base++;}
  for(unsigned v=0;v<=full;v+=2){array<int,12>w;if(!coord(v,w))continue;if(addT(mm,r,base,w.data()))good[v]=w;}
  return true;}
 vector<unsigned>path;function<bool(const vector<unsigned>&)>cb;bool stop;
 void rec(unsigned u,unsigned used,int k){if(stop)return;if(used==full){if(!cb(path))stop=true;return;}
  for(int j=0;j<r&&!stop;j++)if(!(used>>j&1)){unsigned v=u^(1u<<j),un=used|1u<<j;if(un==full){rec(v,un,k);continue;}auto it=good.find(nrm(v));if(it==good.end())continue;int kk=k;if(!inC.count(nrm(v))){if(!addT(mm,r,k,it->second.data()))continue;kk++;}
    path.push_back(v);rec(v,un,kk);path.pop_back();}}
 // all tours starting at state u (tours containing u)
 void from(unsigned u,function<bool(const vector<unsigned>&)>f){cb=f;stop=false;auto it=good.find(nrm(u));if(it==good.end())return;int k=base;if(!inC.count(nrm(u))){addT(mm,r,k,it->second.data());k++;}path={u};rec(u,0,k);}
};
