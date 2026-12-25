// Exact check of (*): for corank-1 noncrossing lines a,b,v:  W_a v  meet  W_b v = W_{a,b} v.
// usage: triples TYPE RANK   (A,B,D,E,F,H).  All arithmetic in Z[phi], phi^2=phi+1 (exact integers).
#include <bits/stdc++.h>
using namespace std;
struct Z{int a,b;Z(int a=0,int b=0):a(a),b(b){}
 Z operator+(Z o)const{return{a+o.a,b+o.b};}Z operator-(Z o)const{return{a-o.a,b-o.b};}
 Z operator*(Z o)const{return{a*o.a+b*o.b,a*o.b+b*o.a+b*o.b};}
 bool operator==(const Z&o)const{return a==o.a&&b==o.b;} bool operator<(const Z&o)const{return a!=o.a?a<o.a:b<o.b;}
 bool zero()const{return !a&&!b;} double val()const{return a+b*1.6180339887498949;}};
int n; typedef array<Z,8> V;
struct H{size_t operator()(const V&v)const{size_t h=1469598103u;for(auto&z:v){h=(h^(unsigned)z.a)*1099511628211ull;h=(h^(unsigned)z.b)*1099511628211ull;h^=h>>29;}return h;}};
struct R{V rt,wt,co;}; // root in simple-root coords, in weight coords, coroot in simple-coroot coords
vector<R> T; Z C[8][8]; // C[i][j]=<alpha_i,alpha_j^vee>
Z pr(const V&v,const V&co){Z s;for(int i=0;i<n;i++)s=s+v[i]*co[i];return s;}
V refl(const V&v,const R&r){Z k=pr(v,r.co);V u=v;for(int i=0;i<n;i++)u[i]=u[i]-k*r.wt[i];return u;}
bool pos(const V&rt){for(int i=0;i<n;i++)if(!rt[i].zero())return rt[i].val()>0;abort();}
int main(int c,char**v_){char ty=v_[1][0];n=atoi(v_[2]);
 for(int i=0;i<n;i++)C[i][i]=2; auto e=[&](int i,int j,Z x,Z y){C[i][j]=x;C[j][i]=y;};
 if(ty=='E'){e(0,2,-1,-1);e(1,3,-1,-1);for(int i=2;i+1<n;i++)e(i,i+1,-1,-1);}
 else if(ty=='D'){for(int i=0;i+2<n;i++)e(i,i+1,-1,-1);e(n-3,n-1,-1,-1);}
 else{for(int i=0;i+1<n;i++)e(i,i+1,-1,-1);
  if(ty=='B')e(n-2,n-1,-2,-1); if(ty=='F')e(1,2,-2,-1); if(ty=='H')e(0,1,Z(0,-1),Z(0,-1));}
 // positive roots by closure under simple reflections
 map<V,int> id; vector<R> S(n);
 for(int i=0;i<n;i++){R r;r.rt[i]=1;r.co[i]=1;for(int j=0;j<n;j++)r.wt[j]=C[i][j];S[i]=r;id[r.rt]=T.size();T.push_back(r);}
 auto act=[&](int i,const R&r){R q=r;Z k=r.wt[i];q.rt[i]=q.rt[i]-k;for(int j=0;j<n;j++)q.wt[j]=q.wt[j]-k*C[i][j];
   Z m;for(int j=0;j<n;j++)m=m+C[i][j]*r.co[j];q.co[i]=q.co[i]-m;return q;};
 for(size_t x=0;x<T.size();x++)for(int i=0;i<n;i++){R q=act(i,T[x]);if(!pos(q.rt))continue;if(!id.count(q.rt)){id[q.rt]=T.size();T.push_back(q);}}
 int N=T.size();
 // lines c^k omega_i
 auto cox=[&](V v){for(int i=n-1;i>=0;i--)v=refl(v,S[i]);return v;};
 set<V> L; for(int i=0;i<n;i++){V w;w[i]=1;V x=w;do{L.insert(x);x=cox(x);}while(!(x==w));}
 vector<V> lines; for(auto&x:L){V m;for(int i=0;i<n;i++)m[i]=Z()-x[i]; if(x<m||!L.count(m))lines.push_back(x);}
 printf("%c%d: reflections %d, lines %zu\n",ty,n,N,lines.size());
 // independent check: the fixed lines of the elements c t (t in T) are exactly these
 {set<int> seen;for(auto&t:T){int cnt=0,w=-1;for(size_t a=0;a<lines.size();a++)if(cox(refl(lines[a],t))==lines[a]){cnt++;w=a;}
   if(cnt!=1){puts("LINE CHECK FAILED");return 1;}seen.insert(w);} if((int)seen.size()!=N||(int)lines.size()!=N){puts("LINE CHECK FAILED");return 1;}}
 // simple systems of parabolics fixing a (and b)
 vector<vector<char>> orth(N,vector<char>(N));for(int a=0;a<N;a++)for(int t=0;t<N;t++)orth[a][t]=pr(lines[a],T[t].co).zero();
 vector<vector<char>> bad(N,vector<char>(N)); // t sends root r to a negative root
 for(int t=0;t<N;t++)for(int r=0;r<N;r++){Z k=pr(T[r].wt,T[t].co);V q=T[r].rt;for(int i=0;i<n;i++)q[i]=q[i]-k*T[t].rt[i];bad[t][r]=!pos(q);}
 auto simple=[&](int a,int b){vector<int> P,G;for(int t=0;t<N;t++)if(orth[a][t]&&orth[b][t])P.push_back(t);
  for(int t:P){bool ok=true;for(int r:P)if(r!=t&&bad[t][r]){ok=false;break;}if(ok)G.push_back(t);}return G;};
 long long tot=0,fail=0;
 for(int i=0;i<n;i++){V w;w[i]=1;unordered_map<V,int,H> ix;vector<V> O{w};ix[w]=0;
  for(size_t x=0;x<O.size();x++)for(int s=0;s<n;s++){V y=refl(O[x],S[s]);if(ix.emplace(y,O.size()).second)O.push_back(y);}
  int M=O.size();vector<vector<int>> pm(N,vector<int>(M));
  for(int t=0;t<N;t++)for(int x=0;x<M;x++)pm[t][x]=ix.at(refl(O[x],T[t]));
  int W=(M+63)/64;vector<vector<uint64_t>> B(N,vector<uint64_t>(W));vector<int> st(M,-1),q;int stamp=0;
  auto orbit=[&](const vector<int>&G){stamp++;q.assign(1,0);st[0]=stamp;for(size_t x=0;x<q.size();x++){int y=q[x];for(int g:G){int z=pm[g][y];if(st[z]!=stamp){st[z]=stamp;q.push_back(z);}}}return q.size();};
  for(int a=0;a<N;a++){auto G=simple(a,a);if((int)G.size()!=n-1){puts("RANK");return 1;}orbit(G);for(int x:q)B[a][x>>6]|=1ull<<(x&63);}
  long long f0=fail;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){size_t p=0;for(int k=0;k<W;k++)p+=__builtin_popcountll(B[a][k]&B[b][k]);
    auto G=simple(a,b);size_t o=orbit(G);tot++;if(p!=o){fail++;if(fail<4)printf("FAIL i=%d a=%d b=%d %zu %zu\n",i,a,b,p,o);}}
  printf(" omega_%d orbit %d pairs %d fails %lld\n",i+1,M,N*(N-1)/2,fail-f0);fflush(stdout);
 }
 printf("%c%d total %lld fails %lld\n",ty,n,tot,fail);
}
