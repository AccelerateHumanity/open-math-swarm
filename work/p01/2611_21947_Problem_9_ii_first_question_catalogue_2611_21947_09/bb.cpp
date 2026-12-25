// Rigorous branch and bound: d_BM(A, tetrahedron) > 3 for the rational square antiprism A.
// Claim checked: for every 4-tuple of outer normals u_1..u_4 (positively spanning), the simplex
// Sigma(u) = {y : <u_i,y> <= h_A(u_i)} admits no homothet r*Sigma + x inside A with r >= 1/3.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <algorithm>
#include <array>
#pragma STDC FENV_ACCESS ON
using namespace std;
struct I{double lo,hi;};
static inline I mk(double a){return {a,a};}
static inline I add(I a,I b){return {-((-a.lo)-b.lo),a.hi+b.hi};}
static inline I sub(I a,I b){return {-((-a.lo)+b.hi),a.hi-b.lo};}
static inline I neg(I a){return {-a.hi,-a.lo};}
static inline I mul(I a,I b){
  double p[4]={a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi};
  double q[4]={(-a.lo)*b.lo,(-a.lo)*b.hi,(-a.hi)*b.lo,(-a.hi)*b.hi};
  double hi=max(max(p[0],p[1]),max(p[2],p[3]));
  double nlo=max(max(q[0],q[1]),max(q[2],q[3]));
  return {-nlo,hi};}
static inline I imax(I a,I b){return {max(a.lo,b.lo),max(a.hi,b.hi)};}
static inline double mag(I a){return max(fabs(a.lo),fabs(a.hi));}
static inline double mig(I a){ if(a.lo>0) return a.lo; if(a.hi<0) return -a.hi; return 0;}
typedef I V3[3];
const int NV=8,NF=10;
double AV[NV][3]; double AF[NF][3]; double AB[NF];
double Z[3]; double R;
static I det3(const I*a,const I*b,const I*c){
  I t1=mul(a[0],sub(mul(b[1],c[2]),mul(b[2],c[1])));
  I t2=mul(a[1],sub(mul(b[0],c[2]),mul(b[2],c[0])));
  I t3=mul(a[2],sub(mul(b[0],c[1]),mul(b[1],c[0])));
  return add(sub(t1,t2),t3);}
struct Box{int ch[4]; double lo[8],hi[8]; int depth;};
// chart c in 0..5: axis c/2 fixed to sign (c%2? -1:+1), remaining two coordinates = params
static void normal(int c,I s,I t,I*u){int ax=c/2; double sg=(c%2)?-1:1; int k=0; I pr[2]={s,t};
  for(int m=0;m<3;m++){ if(m==ax) u[m]=mk(sg); else u[m]=pr[k++]; }}
// ---------- tiny LP (dense simplex, double) ----------
// dual: min sum y_q b_q  s.t. sum_q y_q M_q = e1 (M_q in R^4), y>=0.  returns y (size Q) or empty
static bool lpdual(const vector<array<double,4>>&M,const vector<double>&b,vector<double>&y,double&val){
  int Q=M.size(), m=4, n=Q+m; // artificials
  vector<vector<double>> T(m+1,vector<double>(n+1,0)); vector<int> basis(m);
  double rhs[4]={1,0,0,0};
  for(int i=0;i<m;i++){ double sg=rhs[i]<0?-1:1; for(int q=0;q<Q;q++) T[i][q]=sg*M[q][i]; T[i][Q+i]=1; T[i][n]=sg*rhs[i]; basis[i]=Q+i;}
  auto pivot=[&](int r,int c){ double p=T[r][c]; for(auto&x:T[r]) x/=p; for(int i=0;i<=m;i++) if(i!=r&&T[i][c]!=0){double f=T[i][c]; for(int j=0;j<=n;j++) T[i][j]-=f*T[r][j];} basis[r]=c;};
  auto run=[&](vector<double>cost,int lim)->bool{ // minimize cost over columns < lim
    for(int it=0;it<500;it++){
      // reduced costs
      int ent=-1; double best=-1e-12;
      for(int j=0;j<lim;j++){ double rc=cost[j]; for(int i=0;i<m;i++) rc-=cost[basis[i]]*T[i][j]; if(rc<best){best=rc;ent=j;break;} }
      if(ent<0) return true;
      int lv=-1; double bt=1e300;
      for(int i=0;i<m;i++) if(T[i][ent]>1e-12){ double t=T[i][n]/T[i][ent]; if(t<bt-1e-15){bt=t;lv=i;} }
      if(lv<0) return false;
      pivot(lv,ent);
    } return false;};
  vector<double> c1(n,0); for(int i=0;i<m;i++) c1[Q+i]=1;
  if(!run(c1,n)) return false;
  double inf=0; for(int i=0;i<m;i++) if(basis[i]>=Q) inf+=T[i][n];
  if(inf>1e-9) return false;
  for(int i=0;i<m;i++) if(basis[i]>=Q){ for(int j=0;j<Q;j++) if(fabs(T[i][j])>1e-9){pivot(i,j);break;} }
  vector<double> c2(n,0); for(int q=0;q<Q;q++) c2[q]=b[q];
  for(int i=0;i<m;i++) if(basis[i]>=Q) { /* redundant row */ }
  if(!run(c2,Q)) return false;
  y.assign(Q,0); val=0; for(int i=0;i<m;i++) if(basis[i]<Q){ y[basis[i]]=max(0.0,T[i][n]); val+=b[basis[i]]*y[basis[i]]; }
  return true;}
// ---------- box evaluation ----------
long long nbox=0,nlp=0,npruneSpan=0,npruneFar=0,ncert=0; int maxdepth=0;
struct Ev{ bool ok; I sig[4][3]; };
// compute normals, support values, vertices; returns code: 0 prune(no feasible u), 1 vertices ok, 2 need split
static int evalbox(const Box&B, I sig[4][3]){
  I u[4][3], h[4];
  for(int i=0;i<4;i++){ normal(B.ch[i],I{B.lo[2*i],B.hi[2*i]},I{B.lo[2*i+1],B.hi[2*i+1]},u[i]);
    I hv=mk(-1e300); bool first=true;
    for(int v=0;v<NV;v++){ I s=add(add(mul(u[i][0],mk(AV[v][0])),mul(u[i][1],mk(AV[v][1]))),mul(u[i][2],mk(AV[v][2])));
      if(first){hv=s;first=false;} else hv=imax(hv,s);} h[i]=hv; }
  { // polar test: (1/3)Sigma+x in A forces Sigma in R*B, i.e. conv(0,w_i) contains B/R, w_i=u_i/h_i
    I w[4][3]; double wc[4][3];
    for(int i=0;i<4;i++){ if(!(h[i].lo>0)) { goto skip; }
      I inv{-((-1.0)/h[i].hi),1.0/h[i].lo}; for(int m=0;m<3;m++){ w[i][m]=mul(u[i][m],inv); wc[i][m]=0.5*(w[i][m].lo+w[i][m].hi);} }
    {
    vector<array<double,3>> dirs;
    for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)for(int c=-1;c<=1;c++) if(a||b||c) dirs.push_back({(double)a,(double)b,(double)c});
    for(int j=0;j<4;j++){ int id[3],k=0; for(int i=0;i<4;i++) if(i!=j) id[k++]=i;
      double e1[3],e2[3],e[3]; for(int m=0;m<3;m++){e1[m]=wc[id[1]][m]-wc[id[0]][m]; e2[m]=wc[id[2]][m]-wc[id[0]][m];}
      e[0]=e1[1]*e2[2]-e1[2]*e2[1]; e[1]=e1[2]*e2[0]-e1[0]*e2[2]; e[2]=e1[0]*e2[1]-e1[1]*e2[0];
      double s=e[0]*wc[id[0]][0]+e[1]*wc[id[0]][1]+e[2]*wc[id[0]][2]; double ws=e[0]*wc[j][0]+e[1]*wc[j][1]+e[2]*wc[j][2];
      if(ws>s) for(int m=0;m<3;m++) e[m]=-e[m];
      double mx=max(fabs(e[0]),max(fabs(e[1]),fabs(e[2]))); if(!(mx>0)) continue; for(int m=0;m<3;m++) e[m]/=mx;
      dirs.push_back({e[0],e[1],e[2]}); }
    for(auto&e:dirs){ double mx=max(fabs(e[0]),max(fabs(e[1]),fabs(e[2]))); if(mx<1) continue; // ensures |e|>=1
      bool all=true; for(int i=0;i<4&&all;i++){ I s=add(add(mul(w[i][0],mk(e[0])),mul(w[i][1],mk(e[1]))),mul(w[i][2],mk(e[2]))); if(!(s.hi<1.0/R*0.999999)) all=false; }
      if(all){npruneSpan++; return 0;} }
    }
    skip:;
  }
  // if some fixed direction w has <u_i,w> > 0 for all i, the u_i do not positively span
  for(int a=-1;a<=1;a++)for(int b=-1;b<=1;b++)for(int c=-1;c<=1;c++){ if(!a&&!b&&!c) continue; bool all=true;
    for(int i=0;i<4&&all;i++){ I s=add(add(mul(u[i][0],mk(a)),mul(u[i][1],mk(b))),mul(u[i][2],mk(c))); if(!(s.lo>0)) all=false; }
    if(all){npruneSpan++; return 0;} }
  // alpha_j = (-1)^j det(u without j)
  I D[4]; bool canpos=true,canneg=true;
  for(int j=0;j<4;j++){ int idx[3],k=0; for(int i=0;i<4;i++) if(i!=j) idx[k++]=i;
    D[j]=det3(u[idx[0]],u[idx[1]],u[idx[2]]); I al=(j%2)?neg(D[j]):D[j];
    if(!(al.hi>0)) canpos=false; if(!(al.lo<0)) canneg=false; }
  if(!canpos&&!canneg){npruneSpan++; return 0;}
  bool split=false;
  for(int j=0;j<4;j++){ int idx[3],k=0; for(int i=0;i<4;i++) if(i!=j) idx[k++]=i;
    // solve <u_a,x>=h_a for a in idx via Cramer: x_m = det(with column m replaced by h)/D
    I Nm[3];
    for(int m=0;m<3;m++){ I r0[3],r1[3],r2[3];
      for(int q=0;q<3;q++){ r0[q]=(q==m)?h[idx[0]]:u[idx[0]][q]; r1[q]=(q==m)?h[idx[1]]:u[idx[1]][q]; r2[q]=(q==m)?h[idx[2]]:u[idx[2]][q]; }
      Nm[m]=det3(r0,r1,r2);}
    double dm=mag(D[j]); double nm=0; for(int m=0;m<3;m++) nm=max(nm,mig(Nm[m]));
    if(nm>R*dm*1.0000001){npruneFar++; return 0;} // vertex certainly beyond radius R (coordinate-wise)
    if(!(D[j].lo>0||D[j].hi<0)){split=true; continue;}
    I inv;
    // inv of [lo,hi] positive: [1/hi down, 1/lo up]
    if(D[j].lo>0) inv=I{-((-1.0)/D[j].hi),1.0/D[j].lo}; else inv=I{-((-1.0)/D[j].hi),1.0/D[j].lo};
    for(int m=0;m<3;m++) sig[j][m]=mul(Nm[m],inv);
  }
  return split?2:1;}
static bool certify(I sig[4][3], const vector<double>&y){
  I Den=mk(0),N=mk(0),g[3]={mk(0),mk(0),mk(0)};
  for(int j=0;j<4;j++) for(int k=0;k<NF;k++){ double w=y[j*NF+k]; if(w<=0) continue; I W=mk(w);
    I s=add(add(mul(sig[j][0],mk(AF[k][0])),mul(sig[j][1],mk(AF[k][1]))),mul(sig[j][2],mk(AF[k][2])));
    Den=add(Den,mul(W,s)); N=add(N,mul(W,mk(AB[k]))); for(int m=0;m<3;m++) g[m]=add(g[m],mul(W,mk(AF[k][m]))); }
  I rhs=N; for(int m=0;m<3;m++) rhs=add(rhs,mul(mk(mag(g[m])),mk(Z[m])));
  rhs=mul(rhs,mk(3.0));
  return Den.lo>rhs.hi;}
static bool solvelp(const Box&B, vector<double>&y, double&rval){
  // midpoint, double (non-rigorous; only used to produce candidate certificates)
  Box C=B; for(int q=0;q<8;q++){ C.lo[q]=C.hi[q]=0.5*(B.lo[q]+B.hi[q]); }
  I sig[4][3]; if(evalbox(C,sig)!=1) return false;
  vector<array<double,4>> M; vector<double> b;
  for(int j=0;j<4;j++) for(int k=0;k<NF;k++){ double s=0; for(int m=0;m<3;m++) s+=0.5*(sig[j][m].lo+sig[j][m].hi)*AF[k][m];
    M.push_back({s,AF[k][0],AF[k][1],AF[k][2]}); b.push_back(AB[k]); }
  nlp++; return lpdual(M,b,y,rval);}
int main(int argc,char**argv){
  fesetround(FE_UPWARD);
  double P=7071;
  double vv[8][3]={{10000,0,-5000},{0,10000,-5000},{-10000,0,-5000},{0,-10000,-5000},{P,P,5000},{-P,P,5000},{-P,-P,5000},{P,-P,5000}};
  for(int v=0;v<8;v++) for(int m=0;m<3;m++) AV[v][m]=vv[v][m];
  FILE*f=fopen(argv[1],"r"); int nf; if(fscanf(f,"%d",&nf)!=1||nf!=NF) return 1;
  for(int k=0;k<NF;k++) if(fscanf(f,"%lf %lf %lf %lf",&AF[k][0],&AF[k][1],&AF[k][2],&AB[k])!=4) return 1;
  Z[0]=10000;Z[1]=10000;Z[2]=5000;
  R=3*21100; // 3*diam(A), diam(A)=sqrt(17071^2+7071^2+10000^2)=21010 < 21100
  int c1=atoi(argv[2]),c2=atoi(argv[3]); // which chart multisets to do: index range
  int maxd=argc>4?atoi(argv[4]):200;
  long long unresolved=0; int idx=0;
  for(int a=0;a<6;a++)for(int b=a;b<6;b++)for(int c=b;c<6;c++)for(int d=c;d<6;d++){
    if(idx<c1||idx>=c2){idx++;continue;} idx++;
    Box B; B.ch[0]=a;B.ch[1]=b;B.ch[2]=c;B.ch[3]=d; for(int q=0;q<8;q++){B.lo[q]=-1;B.hi[q]=1;} B.depth=0;
    vector<pair<Box,vector<double>>> st; st.push_back({B,{}});
    while(!st.empty()){ auto [bx,y]=st.back(); st.pop_back(); nbox++; maxdepth=max(maxdepth,bx.depth); if((nbox&((1<<20)-1))==0) fprintf(stderr,"  boxes %lld lp %lld cert %lld span %lld far %lld depth %d stack %zu unres %lld\n",nbox,nlp,ncert,npruneSpan,npruneFar,bx.depth,st.size(),unresolved);
      I sig[4][3]; int code=evalbox(bx,sig);
      if(code==0) continue;
      if(code==1){ if(!y.empty()&&certify(sig,y)){ncert++;continue;}
        vector<double> y2; double rv; if(solvelp(bx,y2,rv)){ if(1.0/rv<=3.0){ printf("BAD center ratio %.9f ch %d%d%d%d\n",1.0/rv,a,b,c,d); for(int q=0;q<8;q++) printf("%g ",0.5*(bx.lo[q]+bx.hi[q])); printf("\n"); fflush(stdout);}
          if(certify(sig,y2)){ncert++;continue;} y=y2; } }
      if(bx.depth>=maxd){unresolved++; if(unresolved<=5){ fprintf(stderr,"UNRES code %d:",code); for(int q=0;q<8;q++) fprintf(stderr," [%.5f,%.5f]",bx.lo[q],bx.hi[q]); fprintf(stderr,"\n");} continue;}
      int w=0; double ww=-1; for(int q=0;q<8;q++) if(bx.hi[q]-bx.lo[q]>ww){ww=bx.hi[q]-bx.lo[q];w=q;}
      double mid=0.5*(bx.lo[w]+bx.hi[w]);
      Box L=bx,Rb=bx; L.hi[w]=mid; Rb.lo[w]=mid; L.depth=Rb.depth=bx.depth+1;
      st.push_back({L,y}); st.push_back({Rb,y});
    }
    fprintf(stderr,"chart %d%d%d%d done boxes %lld lp %lld unresolved %lld\n",a,b,c,d,nbox,nlp,unresolved);
  }
  printf("TOTAL boxes %lld lp %lld cert %lld pruneSpan %lld pruneFar %lld maxdepth %d unresolved %lld\n",nbox,nlp,ncert,npruneSpan,npruneFar,maxdepth,unresolved);
}
