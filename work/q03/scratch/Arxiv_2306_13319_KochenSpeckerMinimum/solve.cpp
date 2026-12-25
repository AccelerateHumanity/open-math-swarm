// Stage 2.  For each basis structure GB (3-uniform hypergraph on n vectors) decide whether there is a set X of
// extra edges such that G = GB+X is squarefree (no C4 subgraph), has no triangle except the bases, has minimum
// degree >= 3, has no 010-colouring, and contains no graph of the obstruction library.
// usage: solve n structs.bin lib.txt part parts out.txt [count] [noedge] [nosym] [maxsec S]
#include <cadical.hpp>
#include <bits/stdc++.h>
#define set nset
extern "C" {
#include "nauty.h"
}
#undef set
using namespace std; typedef unsigned u32; typedef unsigned long long u64;
static inline void addE(graph*g,int a,int b){ g[a]|=bit[b]; g[b]|=bit[a]; }
static inline int ctz(u32 x){return __builtin_ctz(x);} static inline int pop(u32 x){return __builtin_popcount(x);}
int n; bool countMode=false, edgeMin=true, sym=true; 
struct Obs{int m; vector<pair<int,int>> e; vector<int> order; vector<u32> back; vector<int> deg; long hits=0; int id;};
vector<Obs> lib; vector<int> prio;
static vector<vector<int>> gens; static int genN;
static void autoproc(int count,int*perm,int*orbits,int numorbits,int stabvertex,int nn){ gens.emplace_back(perm,perm+genN); }

static void loadLib(const char*f){ ifstream in(f); string s; int id=0; while(getline(in,s)){ if(s.empty())continue; stringstream ss(s); Obs o; int ne; ss>>o.m>>ne; string t; while(ss>>t){ int a,b; if(sscanf(t.c_str(),"%d-%d",&a,&b)!=2) abort(); o.e.push_back({a,b}); } if((int)o.e.size()!=ne) {fprintf(stderr,"bad lib line\n");exit(5);} 
    o.id=id++; vector<u32> ad(o.m,0); for(auto&p:o.e){ad[p.first]|=1u<<p.second;ad[p.second]|=1u<<p.first;}
    o.deg.resize(o.m); for(int i=0;i<o.m;i++) o.deg[i]=pop(ad[i]);
    vector<char> used(o.m,0); u32 um=0; // order: start max degree, then most back-neighbours
    for(int k=0;k<o.m;k++){ int b=-1,bs=-1; for(int v=0;v<o.m;v++) if(!used[v]){ int sc=pop(ad[v]&um)*100+o.deg[v]; if(sc>bs){bs=sc;b=v;} } used[b]=1; um|=1u<<b; o.order.push_back(b); }
    vector<int> pos(o.m); for(int k=0;k<o.m;k++) pos[o.order[k]]=k;
    for(int k=0;k<o.m;k++){ u32 bk=0; for(int v=0;v<o.m;v++) if((ad[o.order[k]]>>v&1)&&pos[v]<k) bk|=1u<<pos[v]; o.back.push_back(bk);} 
    lib.push_back(o);} for(int i=0;i<(int)lib.size();i++) prio.push_back(i); }

static u32 adjG[32]; static u32 degGE[40]; static int img[40]; 
static bool mrec(const Obs&o,int k,u32 used){ if(k==o.m) return true; u32 c=~used & degGE[o.deg[o.order[k]]]; u32 b=o.back[k]; while(b){int j=ctz(b);b&=b-1;c&=adjG[img[j]];} while(c){int v=ctz(c);c&=c-1; img[k]=v; if(mrec(o,k+1,used|1u<<v)) return true;} return false; }
static bool match(const Obs&o,int nn,vector<int>&mp){ if(o.m>nn) return false; if(!mrec(o,0,nn==32?0:~((1u<<nn)-1))) return false; mp.assign(o.m,0); for(int k=0;k<o.m;k++) mp[o.order[k]]=img[k]; return true; }

struct Term: CaDiCaL::Terminator{ double t_end=1e300; bool terminate() override { return (double)time(0)>t_end; } } term;

static double maxsec=1e9;

static int solveOne(const unsigned char*rec, vector<vector<u32>>&cands, long&ncalls, string&why)
{
  int b=rec[0]; u32 base[32]; u32 gb[32]={0}; int bdeg[32]={0};
  for(int i=0;i<b;i++){ u32 m=0; for(int k=0;k<3;k++) m|=1u<<rec[1+3*i+k]; base[i]=m; for(int k=0;k<3;k++){int v=rec[1+3*i+k]; gb[v]|=m&~(1u<<v); bdeg[v]++;} }
  u32 d2[32],d3[32]; // within distance 2 / 3
  for(int v=0;v<n;v++){ u32 t=gb[v]|1u<<v; u32 r=t; for(u32 w=t;w;w&=w-1) r|=gb[ctz(w)]; d2[v]=r; u32 q=r; for(u32 w=r;w;w&=w-1) q|=gb[ctz(w)]; d3[v]=q; }
  // exact transversals of GB (= 010-colourings of GB)
  static vector<u32> tr; tr.clear();
  { // recursion
    struct R{ static void go(int b,const u32*base,const u32*gb,u32 S,u32 F,u32 cov){ // S chosen, F forbidden
        int best=-1,bc=4; u32 bm=0; for(int i=0;i<b;i++) if(!(cov>>i&1)){ u32 m=base[i]&~F; int c=pop(m); if(c<bc){bc=c;best=i;bm=m;if(c==0)return;} }
        if(best<0){ tr.push_back(S); return; }
        u32 F2=F; while(bm){ int v=ctz(bm); bm&=bm-1; u32 c2=cov; for(int i=0;i<b;i++) if(base[i]>>v&1) c2|=1u<<i; 
           go(b,base,gb,S|1u<<v,F2|gb[v]|1u<<v,c2); F2|=1u<<v; } } };
    R::go(b,base,gb,0,0,0);
  }
  static int var[32][32]; int nv=0; vector<pair<int,int>> pr(1);
  u32 co[32]={0}; for(u32 S:tr) for(u32 w=S;w;w&=w-1) co[ctz(w)]|=S;
  u32 allow[32]; u32 all=(n==32)?~0u:((1u<<n)-1);
  for(int u=0;u<n;u++) allow[u]=all&~d3[u]&(edgeMin?co[u]:~0u);
  for(int u=0;u<n;u++) for(int v=0;v<n;v++) var[u][v]=0;
  for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(allow[u]>>v&1){ var[u][v]=var[v][u]=++nv; pr.push_back({u,v}); }
  // per-transversal number of allowed pairs
  static vector<pair<int,u32>> ts; ts.clear();
  for(u32 S:tr){ int c=0; for(u32 w=S;w;w&=w-1) c+=pop(allow[ctz(w)]&S); if(c==0){ why="T"; return 0; } ts.push_back({c,S}); }
  for(int v=0;v<n;v++) if(pop(gb[v])<3 && allow[v]==0){ why="D"; return 0; }
  sort(ts.begin(),ts.end());
  CaDiCaL::Solver s; s.set("quiet",1);
  double t0=time(0); term.t_end=t0+maxsec; s.connect_terminator(&term);
  s.reserve(nv);
  int extra=nv;
  // eager binary clauses
  for(int w=0;w<n;w++) for(u32 a=allow[w];a;a&=a-1){ int u=ctz(a); for(u32 c=allow[w]&d2[u]&~((2u<<u)-1);c;c&=c-1){ int v=ctz(c); s.add(-var[u][w]);s.add(-var[v][w]);s.add(0);} }
  for(int e=1;e<=nv;e++){ int u=pr[e].first,v=pr[e].second; for(u32 a=gb[u];a;a&=a-1){int p=ctz(a); for(u32 c=gb[v];c;c&=c-1){int q=ctz(c); if(p!=q&&var[p][q]>e){ s.add(-e);s.add(-var[p][q]);s.add(0);} } } }
  // degree
  for(int v=0;v<n;v++) if(pop(gb[v])<3){ for(u32 a=allow[v];a;a&=a-1) s.add(var[v][ctz(a)]); s.add(0);} 
  auto addTr=[&](u32 S){ for(u32 w=S;w;w&=w-1){int u=ctz(w); for(u32 a=allow[u]&S&~((2u<<u)-1);a;a&=a-1) s.add(var[u][ctz(a)]);} s.add(0); };
  size_t K=min<size_t>(ts.size(),400); for(size_t i=0;i<K;i++) addTr(ts[i].second);
  // symmetry
  if(sym){ static graph g[64]; int nn=n+b; fill(g,g+64,0); for(int i=0;i<b;i++) for(u32 w=base[i];w;w&=w-1) addE(g,ctz(w),n+i);
    static int lab[64],ptn[64],orb[64]; static DEFAULTOPTIONS_GRAPH(o); statsblk st; for(int i=0;i<nn;i++){lab[i]=i;ptn[i]=1;} ptn[n-1]=0;ptn[nn-1]=0; o.defaultptn=FALSE; o.userautomproc=autoproc; gens.clear(); genN=n; densenauty(g,lab,ptn,orb,&o,&st,1,nn,NULL);
    if(!gens.empty()){ // closure up to a limit; every group element gives a valid lex-leader constraint (same variable order)
      std::set<vector<int>> grp(gens.begin(),gens.end()); vector<vector<int>> q(gens.begin(),gens.end());
      for(size_t i=0;i<q.size()&&q.size()<60;i++) for(auto&h:gens){ if(q.size()>=60)break; vector<int> c(n); for(int k=0;k<n;k++) c[k]=q[i][h[k]]; if(grp.insert(c).second) q.push_back(c); }
      for(auto&p:q){ bool id=true; for(int k=0;k<n;k++) if(p[k]!=k) id=false; if(id) continue;
        // x >=lex x∘p : chain of equalities, truncated at 40 moved variables (truncation keeps it a consequence)
        int prev=0; int cnt=0; for(int e=1;e<=nv&&cnt<40;e++){ int f=var[p[pr[e].first]][p[pr[e].second]]; if(!f){fprintf(stderr,"aut error\n");exit(6);} if(f==e) continue; cnt++;
          // prev -> (e or not f)
          if(prev) s.add(-prev); s.add(e); s.add(-f); s.add(0);
          int nx=++extra; // (prev & e==f) -> nx
          if(prev) s.add(-prev); s.add(e); s.add(f); s.add(nx); s.add(0);
          if(prev) s.add(-prev); s.add(-e); s.add(-f); s.add(nx); s.add(0);
          prev=nx; } } } }
  bool found=false; 
  static vector<int> cl; 
  for(;;){ ncalls++; int r=s.solve(); if(r==20){ why=found?"C":"U"; return found?1:0; } if(r!=10){ why="X"; return 2; }
    for(int v=0;v<n;v++) adjG[v]=gb[v]; vector<int> on; for(int e=1;e<=nv;e++) if(s.val(e)>0){ on.push_back(e); int u=pr[e].first,v=pr[e].second; adjG[u]|=1u<<v; adjG[v]|=1u<<u; }
    bool viol=false; auto lit=[&](int a,int c){ if(var[a][c]) cl.push_back(-var[a][c]); }; auto flush=[&](){ if(cl.empty()){fprintf(stderr,"empty clause\n");exit(7);} for(int l:cl) s.add(l); s.add(0); cl.clear(); viol=true; };
    for(int e:on){ int u=pr[e].first,v=pr[e].second; for(u32 c=adjG[u]&adjG[v];c;c&=c-1){ int w=ctz(c); lit(u,v);lit(u,w);lit(v,w); flush(); } }
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++){ u32 c=adjG[u]&adjG[v]; if(pop(c)>=2){ for(u32 x=c;x;x&=x-1) for(u32 y=x&(x-1);y;y&=y-1){ int p=ctz(x),q=ctz(y); 
        // GB alone has no C4, so at least one X edge is present
        lit(u,p);lit(u,q);lit(v,p);lit(v,q); flush(); } } }
    if(viol) continue;
    int added=0; for(size_t i=0;i<ts.size()&&added<30;i++){ u32 S=ts[i].second; bool ok=true; for(u32 w=S;w&&ok;w&=w-1) if(adjG[ctz(w)]&S) ok=false; if(ok){ addTr(S); added++; } }
    if(added) continue;
    if(!countMode){ for(int d=0;d<40;d++){ degGE[d]=0; } for(int v=0;v<n;v++) for(int d=0;d<=pop(adjG[v]);d++) degGE[d]|=1u<<v;
      int got=0; vector<int> mp; for(size_t i=0;i<prio.size()&&got<3;i++){ Obs&o=lib[prio[i]]; if(match(o,n,mp)){ got++; o.hits++; vector<int> c; bool any=false; for(auto&p:o.e){ int a=mp[p.first],d=mp[p.second]; if(var[a][d]) {c.push_back(-var[a][d]);any=true;} else if(!(gb[a]>>d&1)){fprintf(stderr,"match error\n");exit(8);} }
            if(!any){ why="B"; return 0; } for(int l:c) s.add(l); s.add(0); if(i>0){ int x=prio[i]; prio.erase(prio.begin()+i); prio.insert(prio.begin()+i/2,x);} } }
      if(got) continue; }
    // candidate
    found=true; cands.emplace_back(adjG,adjG+n);
    if(countMode){ vector<char> isOn(nv+1,0); for(int e:on) isOn[e]=1; for(int e=1;e<=nv;e++) s.add(isOn[e]?-e:e); s.add(0); }
    else { for(int e:on) s.add(-e); s.add(0); } // supersets of a candidate are blocked
    if(on.empty()){ why="C"; return 1; }
  }
}
static vector<u64> canonG(const vector<u32>&G){ static graph g[64],h[64]; int lab[64],ptn[64],orb[64]; static DEFAULTOPTIONS_GRAPH(o); statsblk st; fill(g,g+64,0); for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(G[u]>>v&1) addE(g,u,v); o.getcanon=TRUE; densenauty(g,lab,ptn,orb,&o,&st,1,n,h); return vector<u64>(h,h+n); }
int main(int argc,char**argv){
  if(argc<7){fprintf(stderr,"args\n");return 2;} n=atoi(argv[1]); loadLib(argv[3]); int part=atoi(argv[4]),parts=atoi(argv[5]); FILE*out=fopen(argv[6],"w"); long lim=1L<<60; int minb=0;
  for(int i=7;i<argc;i++){ string a=argv[i]; if(a=="count")countMode=true; else if(a=="noedge")edgeMin=false; else if(a=="nosym")sym=false; else if(a=="maxsec")maxsec=atof(argv[++i]); else if(a=="lim")lim=atol(argv[++i]); else if(a=="minb")minb=atoi(argv[++i]); else if(a=="lib")lib.resize(atoi(argv[++i])); }
  prio.clear(); for(int i=0;i<(int)lib.size();i++) prio.push_back(i);
  FILE*f=fopen(argv[2],"rb"); unsigned char rec[200]; long idx=0,done=0,skipped=0; map<string,long> st; long calls=0; map<int,double> tb; map<int,long> nb; std::set<vector<u64>> cs; double T=clock();
  int c; while((c=fgetc(f))!=EOF){ rec[0]=c; if(fread(rec+1,1,3*c,f)!=(size_t)3*c){fprintf(stderr,"short\n");return 3;} long id=idx++; if(id%parts!=part) continue; if(done>=lim) break; done++; if(c<minb){skipped++;continue;}
    vector<vector<u32>> cands; string why; double t=clock(); int r=solveOne(rec,cands,calls,why); double dt=(clock()-t)/CLOCKS_PER_SEC; tb[c]+=dt; nb[c]++; st[why]++;
    if(countMode){ for(auto&G:cands) cs.insert(canonG(G)); }
    else for(auto&G:cands){ fprintf(out,"CAND %ld b=%d",id,c); for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(G[u]>>v&1) fprintf(out," %d-%d",u,v); fprintf(out,"\n"); }
    if(r==2) fprintf(out,"TIMEOUT %ld b=%d\n",id,c); if(dt>5) fprintf(out,"SLOW %ld b=%d %.1f %s\n",id,c,dt,why.c_str()); fflush(out); }
  fprintf(out,"DONE n=%d part=%d/%d records=%ld done=%ld skipped=%ld calls=%ld cpu=%.1f",n,part,parts,idx,done,skipped,calls,(clock()-T)/CLOCKS_PER_SEC); for(auto&x:st) fprintf(out," %s=%ld",x.first.c_str(),x.second); if(countMode) fprintf(out," CANDIDATES=%zu",cs.size()); fprintf(out,"\n"); for(auto&x:tb) fprintf(out,"  b=%d n=%ld t=%.2f\n",x.first,nb[x.first],x.second); fclose(out);
}
