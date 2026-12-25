// Annealing search for instances without EFX+PO allocation.
// All PO type-allocations are enumerated by DP over good types with strict-dominance pruning.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> VI;
double SW=0; int n,T; mt19937_64 rng;
struct Inst{ VI c; VI a,b; };           // c[type mask] counts, a_i>b_i
struct St{ array<int,6> u; int par; int comp; };
static vector<VI> compsCache[40];
void gen(int k,int c,VI&cur,vector<VI>&o){ if(k==1){cur.push_back(c);o.push_back(cur);cur.pop_back();return;} for(int x=0;x<=c;x++){cur.push_back(x);gen(k-1,c-x,cur,o);cur.pop_back();}}
const vector<VI>& comps(int c){ if(compsCache[c].empty()){VI cur;gen(n,c,cur,compsCache[c]);} return compsCache[c]; }
// returns count EFX&PO, sets npo; -1 if too large
long capS=60000;
int solve(const Inst&I,long&npo,double&minviol,vector<VI>*wit=nullptr){
  vector<int> ty; for(int t=0;t<T;t++) if(I.c[t]) ty.push_back(t);
  sort(ty.begin(),ty.end(),[&](int x,int y){return I.c[x]<I.c[y];});
  vector<vector<St>> L(1); St z; z.u.fill(0); z.par=-1;z.comp=0; L[0].push_back(z);
  for(size_t k=0;k<ty.size();k++){
    int t=ty[k]; auto&C=comps(I.c[t]); vector<St> N; 
    if((long)L[k].size()*(long)C.size()>3000000) return -1;
    N.reserve(L[k].size()*C.size());
    int val[6]; for(int i=0;i<n;i++) val[i]=(t>>i&1)?I.a[i]:I.b[i];
    for(size_t p=0;p<L[k].size();p++) for(size_t q=0;q<C.size();q++){ St s=L[k][p]; for(int i=0;i<n;i++) s.u[i]+=C[q][i]*val[i]; s.par=p;s.comp=q; N.push_back(s);}
    // normalized order for early domination: sort by sum u_i/b_i-ish desc
    vector<pair<double,int>> ord(N.size()); for(size_t x=0;x<N.size();x++){double w=0;for(int i=0;i<n;i++)w+=N[x].u[i]*2.0/(I.a[i]+I.b[i]);ord[x]={-w,(int)x};}
    sort(ord.begin(),ord.end());
    vector<array<int,6>> F; vector<St> K; // F distinct frontier vectors
    map<array<int,6>,int> seen;
    size_t lasthit=0;
    for(auto&pr:ord){ St&s=N[pr.second]; auto it=seen.find(s.u); if(it!=seen.end()){ if(it->second) K.push_back(s); continue;}
      bool dom=false; 
      auto chk=[&](const array<int,6>&f){ for(int i=0;i<n;i++) if(f[i]<s.u[i]) return false; return true;};
      if(!F.empty()&&chk(F[lasthit])) dom=true;
      for(size_t x=0;x<F.size()&&!dom;x++) if(chk(F[x])){dom=true;lasthit=x;}
      seen[s.u]=!dom; if(!dom){F.push_back(s.u);K.push_back(s);} 
      if((long)K.size()>capS) return -1; }
    L.push_back(move(K));
  }
  SW=0; npo=L.back().size(); int cnt=0; minviol=1e18;
  int K=ty.size();
  for(auto&s:L.back()){
    static int x[64][6]; const St*q=&s; for(int k=K;k>0;k--){ auto&C=comps(I.c[ty[k-1]]); for(int i=0;i<n;i++) x[k-1][i]=C[q->comp][i]; q=&L[k-1][q->par]; }
    double viol=0,vb=0; 
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j){ int v=0; bool sm=false,any=false; for(int k=0;k<K;k++) if(x[k][j]){any=true; if(ty[k]>>i&1) v+=x[k][j]*I.a[i]; else {v+=x[k][j]*I.b[i]; sm=true;}} 
      if(!any)continue; v-=sm?I.b[i]:I.a[i]; if(v>s.u[i]) {viol+=(double)(v-s.u[i])/I.a[i]; vb+=(double)(v-s.u[i])/I.b[i];} }
    SW+=exp(-2*vb); if(viol==0){cnt++;} minviol=min(minviol,viol);
  }
  return cnt;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int mlo=atoi(argv[2]),mhi=atoi(argv[3]); int secs=atoi(argv[4]); long seed=atol(argv[5]); int rmode=atoi(argv[6]); int maxtypes=argc>7?atoi(argv[7]):99; T=1<<n; rng.seed(seed);
  auto R=[&](int k){return (int)(rng()%k);}; auto U=[&](){return (rng()>>11)*0x1p-53;};
  auto rr=[&](int&a,int&b){ if(rmode==3){ if(R(3)==0){a=2*mhi+1;b=1;} else {b=1+R(6);a=b+1+R(2*b);int g=__gcd(a,b);a/=g;b/=g;} return;} int mode=rmode==2?R(2):rmode; if(mode==0){b=1;a=2+R(max(2,mhi*2/3));} else { b=1+R(7); a=b+1+R(b*(mhi/2)); int g=__gcd(a,b);a/=g;b/=g; } };
  long ev=0; auto t0=time(0); map<int,long> hist; double gbest=1e9; int found=0;
  while(time(0)-t0<secs){
    Inst I; I.c.assign(T,0); I.a.resize(n);I.b.resize(n); for(int i=0;i<n;i++) rr(I.a[i],I.b[i]);
    int m=mlo+R(mhi-mlo+1); int nt=2+R(min(T,maxtypes)-1); VI ts; for(int i=0;i<nt;i++) ts.push_back(R(T)); for(int i=0;i<m;i++) I.c[ts[R(nt)]]++;
    auto eval=[&](Inst&J,int&cnt,long&npo){ double mv; cnt=solve(J,npo,mv); ev++; if(cnt<0) return 1e9; hist[min(cnt,20)]++;
       if(cnt==0){ printf("FOUND n=%d m=%d r=",n,accumulate(J.c.begin(),J.c.end(),0)); for(int i=0;i<n;i++)printf("%d/%d ",J.a[i],J.b[i]); printf(" types:"); for(int t=0;t<T;t++) if(J.c[t]){printf(" ");for(int i=0;i<n;i++)printf("%d",t>>i&1);printf("x%d",J.c[t]);} printf(" minviol %.3f npo %ld\n",mv,npo); fflush(stdout); found++; return -100.0;}
       return (getenv("SOFT")?log(SW)+0.5*log((double)cnt):log((double)cnt))-0.35*log((double)npo); };
    int cnt;long npo; double cur=eval(I,cnt,npo); if(cur>1e8)continue;
    int noimp=0; double best=cur; 
    for(int step=0;step<400&&noimp<150&&time(0)-t0<secs&&found<20;step++){
      Inst J=I; int k=1+R(2); while(k--){ int w=R(10); int s=0; for(int x:J.c)s+=x;
        if(w<5){ int f; do f=R(T); while(!J.c[f]); int g=R(3)?(f^(1<<R(n))):R(T); J.c[f]--;J.c[g]++; }
        else if(w<6){ if(s<mhi) J.c[R(T)]++; } else if(w<7){ if(s>mlo){int f; do f=R(T); while(!J.c[f]); J.c[f]--; } }
        else { int i=R(n); if(R(2)) rr(J.a[i],J.b[i]); else { int na=J.a[i]+(R(2)?1:-1); if(na>J.b[i]) J.a[i]=na; int g=__gcd(J.a[i],J.b[i]);J.a[i]/=g;J.b[i]/=g; } } }
      int nz=0; for(int x:J.c) nz+=x>0; if(nz>maxtypes) continue;
      int c2;long p2; double s2=eval(J,c2,p2); double Tm=0.25*(1-step/400.0)+0.02; if(s2<-50){break;}
      if(s2<cur||U()<exp((cur-s2)/Tm)){I=J;cur=s2;cnt=c2;npo=p2;} if(cur<best-1e-9){best=cur;noimp=0; if(best<gbest){gbest=best; printf("best %.3f cnt=%d npo=%ld r=",best,cnt,npo); for(int i=0;i<n;i++)printf("%d/%d ",I.a[i],I.b[i]); for(int t=0;t<T;t++) if(I.c[t]){printf(" ");for(int i=0;i<n;i++)printf("%d",t>>i&1);printf("x%d",I.c[t]);} puts("");fflush(stdout);} } else noimp++;
    }
    if(found>=20) break;
  }
  printf("evals %ld hist:",ev); for(auto&p:hist)printf(" %d:%ld",p.first,p.second); puts("");
}
