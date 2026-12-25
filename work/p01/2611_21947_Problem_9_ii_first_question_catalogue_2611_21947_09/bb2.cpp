// Rigorous branch and bound in the 12 vertex coordinates of a tetrahedron S inside A:
// shows 1 + sum_i max_v (-lambda_i(v)) > 3 for every S in A with 6 vol(S) >= 6 vol(A)/27.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <array>
#include <algorithm>
#pragma STDC FENV_ACCESS ON
using namespace std;
struct I{double lo,hi;};
static inline I mk(double a){return {a,a};}
static inline I add(I a,I b){return {-((-a.lo)-b.lo),a.hi+b.hi};}
static inline I sub(I a,I b){return {-((-a.lo)+b.hi),a.hi-b.lo};}
static inline I neg(I a){return {-a.hi,-a.lo};}
static inline I mul(I a,I b){
  double p0=a.lo*b.lo,p1=a.lo*b.hi,p2=a.hi*b.lo,p3=a.hi*b.hi;
  double q0=(-a.lo)*b.lo,q1=(-a.lo)*b.hi,q2=(-a.hi)*b.lo,q3=(-a.hi)*b.hi;
  return {-max(max(q0,q1),max(q2,q3)),max(max(p0,p1),max(p2,p3))};}
const int NV=8,NF=10;
double AV[NV][3],AF[NF][3],AB[NF];
const double DMIN=5.058e11;
static I det3(I a0,I a1,I a2,I b0,I b1,I b2,I c0,I c1,I c2){
  return add(sub(mul(a0,sub(mul(b1,c2),mul(b2,c1))),mul(a1,sub(mul(b0,c2),mul(b2,c0)))),mul(a2,sub(mul(b0,c1),mul(b1,c0))));}
// D(q) = det3(q1-q0,q2-q0,q3-q0): alternating affine, barycentric lambda_i(v)=D(q with q_i:=v)/D(q)
static I det4(const I q[4][3]){
  I d[3][3]; for(int j=0;j<3;j++)for(int m=0;m<3;m++) d[j][m]=sub(q[j+1][m],q[0][m]);
  return det3(d[0][0],d[0][1],d[0][2],d[1][0],d[1][1],d[1][2],d[2][0],d[2][1],d[2][2]);}
static void crossI(const I*a,const I*b,I*c){ c[0]=sub(mul(a[1],b[2]),mul(a[2],b[1])); c[1]=sub(mul(a[2],b[0]),mul(a[0],b[2])); c[2]=sub(mul(a[0],b[1]),mul(a[1],b[0])); }
// gradient of D wrt q[j][*]
static void gradD(const I q[4][3], I g[4][3]){
  I d[3][3]; for(int j=0;j<3;j++)for(int m=0;m<3;m++) d[j][m]=sub(q[j+1][m],q[0][m]);
  crossI(d[1],d[2],g[1]); crossI(d[2],d[0],g[2]); crossI(d[0],d[1],g[3]);
  // g0 = -(g1+g2+g3) equals cross products of differences relative to q1: use (q3-q1)x(q2-q1)
  I e1[3],e2[3]; for(int m=0;m<3;m++){ e1[m]=sub(q[3][m],q[1][m]); e2[m]=sub(q[2][m],q[1][m]); } crossI(e1,e2,g[0]);
}
struct Box{double lo[12],hi[12]; int depth;};
long long nbox=0,pOut=0,pVol=0,pSym=0,ncert=0,unres=0; int maxdepth=0;
// evaluate F(q) = sign*( sum_i D_i(w_i) ) + 2 D ... returns lower bound of target expression via mean value form
// target for D>0:  T+ = sum_i(-D_i(w_i)) - 2D > 0 ; for D<0: T- = sum_i D_i(w_i) + 2D > 0
static double lowerT(const Box&B,const int w[4],int sgn){
  I qc[4][3],qb[4][3]; double rad[4][3];
  for(int j=0;j<4;j++)for(int m=0;m<3;m++){double c=0.5*(B.lo[3*j+m]+B.hi[3*j+m]); qc[j][m]=mk(c); qb[j][m]=I{B.lo[3*j+m],B.hi[3*j+m]};
    rad[j][m]=max(B.hi[3*j+m]-c,c-B.lo[3*j+m]);}
  // value at center
  auto Tval=[&](const I q[4][3])->I{ I D=det4(q); I s=mk(0);
    for(int i=0;i<4;i++){ I qq[4][3]; for(int j=0;j<4;j++)for(int m=0;m<3;m++) qq[j][m]=(j==i)?mk(AV[w[i]][m]):q[j][m]; s=add(s,det4(qq)); }
    // sgn=+1: -s-2D ; sgn=-1: s+2D
    I t=add(s,mul(mk(2),D)); return sgn>0?neg(t):t; };
  I Tc=Tval(qc);
  // gradient bound over box: T = sgn' * (sum_i D(q[i:=w_i]) + 2 D(q))
  I G[4][3]; for(int j=0;j<4;j++)for(int m=0;m<3;m++) G[j][m]=mk(0);
  { I g[4][3]; gradD(qb,g); for(int j=0;j<4;j++)for(int m=0;m<3;m++) G[j][m]=add(G[j][m],mul(mk(2),g[j][m])); }
  for(int i=0;i<4;i++){ I qq[4][3]; for(int a=0;a<4;a++)for(int c=0;c<3;c++) qq[a][c]=(a==i)?mk(AV[w[i]][c]):qb[a][c];
    I g[4][3]; gradD(qq,g); for(int j=0;j<4;j++) if(j!=i) for(int m=0;m<3;m++) G[j][m]=add(G[j][m],g[j][m]); }
  double slack=0;
  for(int j=0;j<4;j++)for(int m=0;m<3;m++){ double gm=max(fabs(G[j][m].lo),fabs(G[j][m].hi)); slack=slack+gm*rad[j][m]; }
  return -(slack-Tc.lo); // upward rounding: slack-Tc.lo rounded up, so this is a lower bound
}
int main(int argc,char**argv){
  fesetround(FE_UPWARD);
  double P=7071; double vv[8][3]={{10000,0,-5000},{0,10000,-5000},{-10000,0,-5000},{0,-10000,-5000},{P,P,5000},{-P,P,5000},{-P,-P,5000},{P,-P,5000}};
  for(int v=0;v<8;v++)for(int m=0;m<3;m++)AV[v][m]=vv[v][m];
  FILE*f=fopen(argv[1],"r"); int nf; if(fscanf(f,"%d",&nf)!=1) return 1;
  for(int k=0;k<NF;k++) if(fscanf(f,"%lf %lf %lf %lf",&AF[k][0],&AF[k][1],&AF[k][2],&AB[k])!=4) return 1;
  int maxd=atoi(argv[2]); int split0=argc>3?atoi(argv[3]):0, part=argc>4?atoi(argv[4]):0, nparts=argc>5?atoi(argv[5]):1;
  Box B0; for(int j=0;j<4;j++){B0.lo[3*j]=-10000;B0.hi[3*j]=10000;B0.lo[3*j+1]=-10000;B0.hi[3*j+1]=10000;B0.lo[3*j+2]=-5000;B0.hi[3*j+2]=5000;} B0.depth=0;
  vector<Box> st; st.push_back(B0);
  // pre-split to get parts for parallelism
  vector<Box> init; { vector<Box> q{B0}; for(int s=0;s<split0;s++){ vector<Box> q2; for(auto&b:q){int w=s%12; double mid=0.5*(b.lo[w]+b.hi[w]); Box L=b,R=b; L.hi[w]=mid;R.lo[w]=mid; L.depth=R.depth=b.depth+1; q2.push_back(L);q2.push_back(R);} q=q2;} init=q; }
  st.clear(); for(size_t i=0;i<init.size();i++) if((int)(i%nparts)==part) st.push_back(init[i]);
  while(!st.empty()){ Box b=st.back(); st.pop_back(); nbox++; maxdepth=max(maxdepth,b.depth);
    if((nbox&((1<<22)-1))==0) fprintf(stderr,"  boxes %lld out %lld vol %lld sym %lld cert %lld depth %d stack %zu unres %lld\n",nbox,pOut,pVol,pSym,ncert,b.depth,st.size(),unres);
    // (a) vertex outside A
    bool out=false;
    for(int j=0;j<4&&!out;j++) for(int k=0;k<NF&&!out;k++){ I s=mk(0); for(int m=0;m<3;m++) s=add(s,mul(mk(AF[k][m]),I{b.lo[3*j+m],b.hi[3*j+m]})); if(s.lo>AB[k]) out=true; }
    if(out){pOut++;continue;}
    // (c) symmetry: x-ordering of labels; centroid in wedge 0<=y<=x
    bool sym=false; for(int j=0;j<3;j++) if(b.lo[3*j]>b.hi[3*(j+1)]) sym=true;
    { I cx=mk(0),cy=mk(0); for(int j=0;j<4;j++){cx=add(cx,I{b.lo[3*j],b.hi[3*j]}); cy=add(cy,I{b.lo[3*j+1],b.hi[3*j+1]});}
      if(cy.hi<0) sym=true; if(sub(cy,cx).lo>0) sym=true; }
    if(sym){pSym++;continue;}
    // (b) volume
    I q[4][3]; for(int j=0;j<4;j++)for(int m=0;m<3;m++) q[j][m]=I{b.lo[3*j+m],b.hi[3*j+m]};
    I D=det4(q);
    if(D.lo>-DMIN && D.hi<DMIN){pVol++;continue;}
    // certificate
    if(D.lo>0||D.hi<0){ int sgn=D.lo>0?1:-1;
      // choose w_i at center: maximize -lambda_i = -sgn*D_i(v)
      I qc[4][3]; for(int j=0;j<4;j++)for(int m=0;m<3;m++) qc[j][m]=mk(0.5*(b.lo[3*j+m]+b.hi[3*j+m]));
      int w[4];
      for(int i=0;i<4;i++){ double best=-1e300; for(int v=0;v<NV;v++){ I qq[4][3]; for(int a=0;a<4;a++)for(int c=0;c<3;c++) qq[a][c]=(a==i)?mk(AV[v][c]):qc[a][c];
          I d=det4(qq); double val=-sgn*0.5*(d.lo+d.hi); if(val>best){best=val;w[i]=v;} } }
      // lowerT returns Tc.lo - slack computed with upward rounding; make it rigorous: lower = -( slack - Tc.lo ) upward
      double lt=lowerT(b,w,sgn);
      if(lt>0){ncert++;continue;} // margin covers the rounding of the final subtraction
    }
    if(b.depth>=maxd){unres++; if(unres<=3){fprintf(stderr,"UNRES");for(int q2=0;q2<12;q2++)fprintf(stderr," %.1f:%.1f",b.lo[q2],b.hi[q2]);fprintf(stderr,"\n");} continue;}
    int w=0; double ww=-1; for(int q2=0;q2<12;q2++){ double s=(b.hi[q2]-b.lo[q2])*((q2%3==2)?2:1); if(s>ww){ww=s;w=q2;} }
    double mid=0.5*(b.lo[w]+b.hi[w]); Box L=b,R=b; L.hi[w]=mid;R.lo[w]=mid; L.depth=R.depth=b.depth+1; st.push_back(L); st.push_back(R);
  }
  printf("TOTAL boxes %lld out %lld vol %lld sym %lld cert %lld maxdepth %d unresolved %lld\n",nbox,pOut,pVol,pSym,ncert,maxdepth,unres);
}
