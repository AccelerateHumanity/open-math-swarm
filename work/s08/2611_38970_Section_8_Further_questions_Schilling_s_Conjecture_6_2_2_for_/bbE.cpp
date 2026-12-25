// For a support S (drawn sets), show: no y in the relative interior of simplex(S) is a minimiser of E[T].
// tests on box [l,u]: value  E(y) > Mstar ;  KKT: E[T_{D^c}^2]/2 equal for D in S and <= for all D'.
#include <bits/stdc++.h>
using namespace std; typedef double R;
int s; vector<int> Dr; double Mstar; const double TOL=1e-9;
struct Z{R v[128];};
static int pc[128];
// z_j[X]=sum_{0!=C subset X} (-1)^{|C|+1} lambda_C^{-j}
static bool mom(const vector<int>&S,const R*y,Z&a1,Z&a2,Z&a3,bool third){
  bool ok=true; R w[128]={0}; for(size_t i=0;i<S.size();i++) w[127&~S[i]]+=y[i];
  // miss[C]=sum of y_D with D∩C=∅ i.e. C⊂D^c : superset sum
  for(int b=0;b<7;b++) for(int m=0;m<128;m++) if(!(m>>b&1)) w[m]+=w[m|1<<b];
  a1.v[0]=a2.v[0]=a3.v[0]=0;
  for(int C=1;C<128;C++){ R lam=w[0]-w[C]; // hit rate
    // recompute accurately
    if(lam<1e-12){ok=false; lam=1e-12;}
    R i=1/lam, sg=pc[C]&1?1:-1; a1.v[C]=sg*i; a2.v[C]=sg*i*i; if(third)a3.v[C]=sg*i*i*i; }
  for(int b=0;b<7;b++) for(int m=0;m<128;m++) if(m>>b&1){ a1.v[m]+=a1.v[m^1<<b]; a2.v[m]+=a2.v[m^1<<b]; if(third)a3.v[m]+=a3.v[m^1<<b]; }
  return ok; }
long long cnt; long long LIM;
// lower bound of g(c)+sum d_i (y_i-c_i), d_i in [dl,du], y in box, sum(y-c)=0
static R linlow(int n,const R*l,const R*u,const R*c,const R*dl,const R*du){
  R best=-1e300; // try few shifts mu
  R mids[16]; for(int i=0;i<n;i++) mids[i]=(dl[i]+du[i])/2;
  for(int t=0;t<n;t++){ R mu=mids[t],sum=0; for(int i=0;i<n;i++){ R a=dl[i]-mu,b=du[i]-mu,p=l[i]-c[i],q=u[i]-c[i]; sum+=min(min(a*p,a*q),min(b*p,b*q)); } best=max(best,sum);} return best; }
struct B{R l[12],u[12];};
int run(const vector<int>&S,vector<double>*wit){
  int n=S.size(); vector<B> st; B b0; for(int i=0;i<n;i++){b0.l[i]=0;b0.u[i]=1;} st.push_back(b0); cnt=0; int maxst=0;
  while(!st.empty()){
    B b=st.back(); st.pop_back(); if(++cnt>LIM) return 0;
    // tighten
    bool bad=false; for(int it=0;it<3;it++){ R sl=0,su=0; for(int i=0;i<n;i++){sl+=b.l[i];su+=b.u[i];} if(sl>1+1e-12||su<1-1e-12){bad=true;break;}
      for(int i=0;i<n;i++){ b.u[i]=min(b.u[i],1-(sl-b.l[i])+1e-15); b.l[i]=max(b.l[i],1-(su-b.u[i])-1e-15);} }
    if(bad) continue;
    static Z e1u,e2u,e3u,e1l,e2l,e3l,e1c,e2c,e3c;
    mom(S,b.u,e1u,e2u,e3u,true);
    if(e1u.v[127]>Mstar+TOL) continue;
    bool okl=mom(S,b.l,e1l,e2l,e3l,true);
    // simple KKT: P^X(u)<=P^X<=P^X(l)
    R mxlo=-1; int ds=-1; for(int d:S){ R v=e2u.v[127&~d]; if(v>mxlo)mxlo=v,ds=d; }
    // per-X validity: lambda>0 for all C in X
    R mnhi=1e300; for(int d:Dr){ int X=127&~d; bool ok=true; for(int e=0;e<7;e++) if(X>>e&1){ R lam=0; for(int i=0;i<n;i++) if(S[i]>>e&1) lam+=b.l[i]; if(lam<1e-7) ok=false;} if(ok) mnhi=min(mnhi,e2l.v[X]); }
    if(mxlo>mnhi+TOL*mnhi) continue;
    R c[12]; { R sl=0,su=0; for(int i=0;i<n;i++){sl+=b.l[i];su+=b.u[i];} R t=su>sl?(1-sl)/(su-sl):0; for(int i=0;i<n;i++)c[i]=b.l[i]+t*(b.u[i]-b.l[i]); }
    bool okc=mom(S,c,e1c,e2c,e3c,false);
    if(okl&&okc){
      R dl[12],du[12];
      // E: dE/dy_D = -(e2[127]-e2[D^c])
      for(int i=0;i<n;i++){ int X=127&~S[i]; du[i]=min(0.0,-(e2u.v[127]-e2l.v[X])); dl[i]=-(e2l.v[127]-e2u.v[X]); }
      if(e1c.v[127]+linlow(n,b.l,b.u,c,dl,du)>Mstar+TOL) continue;
      // KKT centred: P^X-P^X' ; d/dy_D P^X=-2(e3[X]-e3[X&~D])
      int d1=-1,d2=-1; R a=-1,z=1e300; for(int d:S) if(e2c.v[127&~d]>a)a=e2c.v[127&~d],d1=d; for(int d:Dr) if(e2c.v[127&~d]<z)z=e2c.v[127&~d],d2=d;
      int X=127&~d1,Y=127&~d2;
      for(int i=0;i<n;i++){ int XD=X&~S[i],YD=Y&~S[i];
        R hiX=e3l.v[X]-e3u.v[XD], loX=max(0.0,e3u.v[X]-e3l.v[XD]), hiY=e3l.v[Y]-e3u.v[YD], loY=max(0.0,e3u.v[Y]-e3l.v[YD]);
        if((X&S[i])==0) hiX=loX=0; if((Y&S[i])==0) hiY=loY=0;
        du[i]=-2*(loX-hiY); dl[i]=-2*(hiX-loY); }
      if(a-z+linlow(n,b.l,b.u,c,dl,du)>TOL*a) continue;
    }
    int k=0; R w=-1; for(int i=0;i<n;i++) if(b.u[i]-b.l[i]>w) w=b.u[i]-b.l[i],k=i;
    if(w<1e-5){ if(wit){wit->assign(c,c+n);} return -1; }
    B p=b,q=b; R m=(b.l[k]+b.u[k])/2; p.u[k]=m; q.l[k]=m; st.push_back(q); st.push_back(p);
  } return 1; }
int main(int argc,char**argv){ // file s Mstar limit
  for(int i=0;i<128;i++)pc[i]=__builtin_popcount(i); s=atoi(argv[2]); Mstar=atof(argv[3]); LIM=atoll(argv[4]);
  for(int m=0;m<128;m++) if(pc[m]==s) Dr.push_back(m);
  ifstream f(argv[1]); string L; int ok=0,tot=0; long long sum=0;
  while(getline(f,L)){ stringstream ss(L); vector<int>S; int x; while(ss>>x)S.push_back(x); vector<double> w; auto t0=clock(); int r=run(S,&w); tot++; ok+=r==1; sum+=cnt;
    if(r!=1||cnt>2000000){ printf("%d n=%zu boxes=%lld %.1fs :",r,S.size(),cnt,double(clock()-t0)/CLOCKS_PER_SEC); for(int d:S){printf(" ");for(int i=0;i<7;i++)if(d>>i&1)printf("%d",i+1);} for(double v:w)printf(" %.4f",v); puts(""); } fflush(stdout);
    if(tot%20==0) fprintf(stderr,"%d ok %d boxes %lld\n",tot,ok,sum); }
  printf("done %d/%d boxes %lld\n",ok,tot,sum); }
