// rich structures: signs of dot (and optionally cross) of all pairs of difference vectors. mode 1: dot only, 3: dot+cross
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __int128 LL;typedef pair<u64,u64> K;
int n,mode;mt19937_64 R;struct P{long long x,y;};typedef array<P,6> C;
struct Hs{size_t operator()(const K&k)const{return (k.first*0x9E3779B97F4A7C15ull)^(k.second*0xC2B2AE3D27D4EB4Full)^(k.first>>31);}};
vector<array<int,2>> pr;vector<array<int,2>> pp;int id[6][6],pi_[20][20];
struct M{int src;bool nd,nc;};vector<vector<M>> pm;
bool code(const C&a,vector<char>&d,vector<char>&c){int m=pp.size();for(int i=0;i<m;i++){auto&u=pr[pp[i][0]],&v=pr[pp[i][1]];LL ux=a[u[1]].x-a[u[0]].x,uy=a[u[1]].y-a[u[0]].y,vx=a[v[1]].x-a[v[0]].x,vy=a[v[1]].y-a[v[0]].y;LL D=ux*vx+uy*vy,X=ux*vy-uy*vx;if(D==0||X==0)return false;d[i]=D>0;c[i]=X>0;}return true;}
K pack(const vector<char>&d,const vector<char>&c,const vector<M>&m,bool f){K k{0,0};int q=pp.size();for(int i=0;i<q;i++){if(mode&1)k.first=k.first*2+(d[m[i].src]^m[i].nd);if(mode&2)k.second=k.second*2+(c[m[i].src]^m[i].nc^f);}return k;}
int main(int ac,char**v){n=atoi(v[1]);mode=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4]));
for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=pr.size();pr.push_back({i,j});}
for(int i=0;i<(int)pr.size();i++)for(int j=i+1;j<(int)pr.size();j++){pi_[i][j]=pi_[j][i]=pp.size();pp.push_back({i,j});}
vector<int>p(n);iota(p.begin(),p.end(),0);do{vector<M>m;for(auto&q:pp){auto u=pr[q[0]],w=pr[q[1]];int a=p[u[0]],b=p[u[1]],c=p[w[0]],d=p[w[1]];int i=id[a][b],j=id[c][d];bool s=(a>b)^(c>d);m.push_back({pi_[i][j],s,(bool)(s^(i>j))});}pm.push_back(m);}while(next_permutation(p.begin(),p.end()));
unordered_map<K,C,Hs>S;unordered_set<K,Hs>ca;vector<K>keys;vector<char>d(pp.size()),c(pp.size());
auto rnd=[&](double r){return (long long)llround(r*(2*(R()>>11)*0x1p-53-1));};auto U=[&]{return (R()>>11)*0x1p-53;};
double B=1e9;long it=0,last=0;auto t0=chrono::steady_clock::now();
while(1){it++;if(it%4096==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)break;C a{};
 if(keys.empty()||R()%50==0){for(int i=0;i<n;i++)a[i]={rnd(B),rnd(B)};}
 else{size_t Z=keys.size();size_t i=(R()%2)?R()%Z:Z-1-R()%min<size_t>(Z,2000);a=S[keys[i]];int m=1+R()%2;while(m--){int j=R()%n,w=R()%4;double r=exp(U()*log(B));
  if(w<=1){a[j].x+=rnd(r);a[j].y+=rnd(r);}else if(w==2){int k=R()%n;a[j]={a[k].x+rnd(r),a[k].y+rnd(r)};}
  else{int k=R()%n,l=R()%n;if(k==l)continue;double r2=min(r,1e6);double u=(U()*2-1)*2;if(R()%2)a[j]={(long long)(a[k].x-u*(a[l].y-a[k].y))+rnd(r2),(long long)(a[k].y+u*(a[l].x-a[k].x))+rnd(r2)};else a[j]={(long long)(a[k].x+u*(a[l].x-a[k].x))+rnd(r2),(long long)(a[k].y+u*(a[l].y-a[k].y))+rnd(r2)};}}
  bool ok=1;for(int j=0;j<n;j++)if(llabs(a[j].x)>4*B||llabs(a[j].y)>4*B)ok=0;if(!ok)continue;}
 if(!code(a,d,c))continue;K r=pack(d,c,pm[0],0);if(ca.size()<30000000){if(!ca.insert(r).second)continue;}
 K b{~0ull,~0ull};for(auto&m:pm)for(int f=0;f<=(mode>>1);f++)b=min(b,pack(d,c,m,f));if(S.count(b))continue;S[b]=a;keys.push_back(b);last=it;}
fprintf(stderr,"n=%d mode %d iters %ld classes %zu last %ld\n",n,mode,it,S.size(),last);
for(auto&k:keys){auto&a=S[k];printf("0");for(int i=0;i<n;i++)printf(" %lld %lld",a[i].x,a[i].y);puts("");}}
