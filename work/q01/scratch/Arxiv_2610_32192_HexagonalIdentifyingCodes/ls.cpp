// Local search: identifying codes of the hexagonal grid periodic under an index-n sublattice, size K < 53*2n/126.
// usage: ls n0 n1 seconds_per_lattice [density bound num den, inclusive=1]
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> H; // d,s,m : lattice gen (d,0),(s,m), 0<=s<d
static mt19937_64 rng(1);
H hnf(long a,long b,long c,long d){ // rows (a,b),(c,d)
  while(b){ long q=d/b; long c2=c-q*a,d2=d-q*b; c=a;d=b;a=c2;b=d2; } // now b=0
  if(a<0)a=-a; if(d<0){c=-c;d=-d;} c=((c%a)+a)%a; return {(int)a,(int)c,(int)d}; }
int main(int ac,char**av){ int n0=atoi(av[1]),n1=atoi(av[2]); double T=atof(av[3]); long P=ac>4?atol(av[4]):53,Q=ac>5?atol(av[5]):126; int inc=ac>6;
 // S3 permuting offsets 0,-e1,-e2 : linear parts on Z^2
 int M[6][4]={{1,0,0,1},{0,1,1,0},{-1,0,-1,1},{1,-1,0,-1},{0,1,-1,-1}/*placeholder checked below*/,{0,0,0,0}};
 vector<array<int,4>> G; {int g1[4]={0,1,1,0},g2[4]={-1,0,-1,1}; set<array<int,4>> S={{1,0,0,1}}; bool ch=true; while(ch){ch=false; auto S2=S; for(auto&x:S2)for(auto g:{g1,g2}){array<int,4>y={x[0]*g[0]+x[1]*g[2],x[0]*g[1]+x[1]*g[3],x[2]*g[0]+x[3]*g[2],x[2]*g[1]+x[3]*g[3]}; if(S.insert(y).second)ch=true;}} G.assign(S.begin(),S.end()); if(G.size()!=6){printf("group %zu\n",G.size());return 1;}}
 for(int n=n0;n<=n1;n++){ int N=2*n; long K=inc?P*N/Q:(P*N-1)/Q; if(!inc && K*55<=23L*N-1) continue; // below Stolee 23/55
  set<H> reps; for(int d=1;d<=n;d++)if(n%d==0)for(int s=0;s<d;s++){H best={INT_MAX,0,0}; for(auto&g:G){best=min(best,hnf(d*g[0],d*g[1],s*g[0]+(n/d)*g[2],s*g[1]+(n/d)*g[3]));} reps.insert(best);}
  int found=0,bestu=1e9,cnt=0; for(auto&h:reps){ int d=h[0],s=h[1],m=h[2];
   auto id=[&](int t,int x,int y){int q=(y>=0?y/m:-((-y+m-1)/m)); y-=q*m; x-=q*s; x=((x%d)+d)%d; return 2*(y*d+x)+t;};
   typedef array<int,3> V; auto nb=[&](V v){vector<V>r; int o[3][2]={{0,0},{-1,0},{0,-1}}; for(auto&p:o) r.push_back(v[0]==0?V{1,v[1]+p[0],v[2]+p[1]}:V{0,v[1]-p[0],v[2]-p[1]}); return r;};
   auto cl=[&](V v){auto r=nb(v); r.push_back(v); return set<V>(r.begin(),r.end());};
   set<vector<int>> cs; for(int y=0;y<m;y++)for(int x=0;x<d;x++)for(int t=0;t<2;t++){V v={t,x,y}; auto a=cl(v); set<int>c; for(auto&w:a)c.insert(id(w[0],w[1],w[2])); cs.insert(vector<int>(c.begin(),c.end()));
     set<V> near; for(auto&w:nb(v)){near.insert(w);for(auto&z:nb(w))if(z!=v)near.insert(z);} for(auto&w:near){auto b=cl(w); set<int>e; for(auto&z:a)if(!b.count(z))e.insert(id(z[0],z[1],z[2])); for(auto&z:b)if(!a.count(z))e.insert(id(z[0],z[1],z[2])); cs.insert(vector<int>(e.begin(),e.end()));}}
   vector<vector<int>> C(cs.begin(),cs.end()); int mC=C.size(); vector<vector<int>> in(N); for(int i=0;i<mC;i++)for(int v:C[i])in[v].push_back(i);
   vector<char> S(N,0); vector<int> cov(mC,0); vector<long> w(mC,1),sc(N,0),tm(N,0); // sc: for v in S loss; not in S gain
   vector<int> U,pos(mC,-1); auto addU=[&](int c){pos[c]=U.size();U.push_back(c);}; auto delU=[&](int c){int p=pos[c];U[p]=U.back();pos[U[p]]=p;U.pop_back();pos[c]=-1;};
   for(int i=0;i<mC;i++){addU(i);for(int v:C[i])sc[v]++;}
   auto add=[&](int v){S[v]=1; sc[v]=0; for(int c:in[v]){ if(cov[c]==0){delU(c); for(int u:C[c])if(u!=v)sc[u]-=w[c]; sc[v]+=w[c];} else if(cov[c]==1){for(int u:C[c])if(u!=v&&S[u])sc[u]-=w[c];} cov[c]++; }};
   auto rem=[&](int v){S[v]=0; sc[v]=0; for(int c:in[v]){cov[c]--; if(cov[c]==0){addU(c);for(int u:C[c])sc[u]+=w[c];} else if(cov[c]==1){for(int u:C[c])if(S[u])sc[u]+=w[c];}}};
   vector<int> L; for(int k=0;k<K;k++){long b=-1;int bv=0,ties=0;for(int v=0;v<N;v++)if(!S[v]){if(sc[v]>b){b=sc[v];bv=v;ties=1;}else if(sc[v]==b&&rng()%++ties==0)bv=v;} add(bv);L.push_back(bv);}
   int bu=U.size(); long it=0; auto t0=chrono::steady_clock::now(); int last=-1;
   while(!U.empty()){ it++; if((it&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T)break;
    int bi=-1; for(int i=0;i<(int)L.size();i++){int v=L[i]; if(v==last)continue; if(bi<0||sc[v]<sc[L[bi]]||(sc[v]==sc[L[bi]]&&tm[v]<tm[L[bi]]))bi=i;}
    int v=L[bi]; rem(v); tm[v]=it; int c=U[rng()%U.size()]; int bv=-1; for(int u:C[c]) if(u!=v||C[c].size()==1) if(bv<0||sc[u]>sc[bv]||(sc[u]==sc[bv]&&tm[u]<tm[bv]))bv=u;
    add(bv);tm[bv]=it;L[bi]=bv;last=bv; for(int c2:U){w[c2]++; for(int u:C[c2])sc[u]++;} bu=min(bu,(int)U.size()); }
   cnt++; bestu=min(bestu,bu); if(U.empty()){found++; printf("FOUND n=%d N=%d K=%ld lattice (%d,0),(%d,%d) it=%ld t=%.2f code:",n,N,K,d,s,m,it,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); if(!inc||found<=2)for(int v=0;v<N;v++)if(S[v])printf(" %d",v); puts("");fflush(stdout);} }
  printf("n=%d N=%d K=%ld dens=%.6f lattices=%d found=%d bestuncov=%d\n",n,N,K,(double)K/N,cnt,found,bestu); fflush(stdout);} }
