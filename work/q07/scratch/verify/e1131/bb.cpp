// rigorous-interval (upward rounding) branch and bound + Hessian enclosure. Independent code.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <algorithm>
using namespace std;
struct I{double l,h;I(double x=0):l(-x),h(x){} I(double a,double b,int):l(-a),h(b){}}; // l = -lower
static inline I operator+(I a,I b){I r;r.l=a.l+b.l;r.h=a.h+b.h;return r;}
static inline I operator-(I a){I r;r.l=a.h;r.h=a.l;return r;}
static inline I operator-(I a,I b){return a+(-b);}
static inline I operator*(I a,I b){double al=-a.l,ah=a.h,bl=-b.l,bh=b.h;I r;
 r.h=max(max(al*bl,al*bh),max(ah*bl,ah*bh));
 r.l=max(max((-al)*bl,(-al)*bh),max((-ah)*bl,(-ah)*bh));return r;}
static inline double mg(I a){return max(a.l,a.h);}
static inline I ball(double r){I x;x.l=r;x.h=r;return x;}
static inline I widen(double x){I r;double e=4e-16;r.l=-x+e;r.h=x+e;return r;}
int n,d;
// Legendre at theta centre: p,dp/dth,d2p/dth2 as intervals
void leg(double th,I*p,I*q,I*w,int end){
 I x,sn; if(end==1){x=I(1);sn=I(0);}else if(end==2){x=I(-1);sn=I(0);}else{x=widen(cos(th));sn=widen(sin(th));}
 // P, P', P'' by recurrences: P_{m+1}'=P_{m-1}'+(2m+1)P_m ; same for P''
 I d1[9],d2[9];p[0]=I(1);p[1]=x;d1[0]=I(0);d1[1]=I(1);d2[0]=d2[1]=I(0);
 for(int m=1;m+1<n;m++){I t=I(2*m+1)*x*p[m]-I(m)*p[m-1];double k=m+1;I iv;iv.h=nextafter(1.0/k,2);iv.l=-nextafter(1.0/k,0);
  p[m+1]=t*iv;d1[m+1]=d1[m-1]+I(2*m+1)*p[m];d2[m+1]=d2[m-1]+I(2*m+1)*d1[m];}
 for(int m=0;m<n;m++){q[m]=-(sn*d1[m]);w[m]=sn*sn*d2[m]-x*d1[m];}
}
// approx symmetric eigen (Jacobi)
void jac(double A[9][9],double V[9][9],double*w){for(int i=0;i<n;i++)for(int j=0;j<n;j++)V[i][j]=i==j;
 for(int sw=0;sw<30;sw++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=A[i][j]*A[i][j];if(o<1e-26)break;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){if(fabs(A[i][j])<1e-300)continue;double th=(A[j][j]-A[i][i])/(2*A[i][j]);double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s=t*c;
   for(int k=0;k<n;k++){double x=A[k][i],y=A[k][j];A[k][i]=c*x-s*y;A[k][j]=s*x+c*y;}
   for(int k=0;k<n;k++){double x=A[i][k],y=A[j][k];A[i][k]=c*x-s*y;A[j][k]=s*x+c*y;}
   for(int k=0;k<n;k++){double x=V[k][i],y=V[k][j];V[k][i]=c*x-s*y;V[k][j]=s*x+c*y;}}}
 for(int i=0;i<n;i++)w[i]=A[i][i];}
struct Box{double lo[5],hi[5];};
const double PIU=3.1415926535897936; // > pi
double lower(const Box&b,double*sc){
 I p[9][9],q[9][9],w[9][9];double R[9]={0};
 for(int i=0;i<n;i++){double c=0;int e=i==0?1:i==n-1?2:0;if(!e){c=(b.lo[i-1]+b.hi[i-1])*.5;R[i]=max(b.hi[i-1]-c,c-b.lo[i-1]);R[i]=max(R[i],b.hi[i-1]+(-c));}
  leg(c,p[i],q[i],w[i],e);}
 double A[9][9],V[9][9],ev[9];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){double s=0;for(int m=0;m<n;m++)s+=(m+.5)*p[i][m].h*p[j][m].h;A[i][j]=s;}
 jac(A,V,ev);double best=-1e300;
 // box ranges of p',p'',p via Bernstein bounds |P_m^{(j)}|<=m^j
 I Q[9][9],W[9][9],P[9][9];
 for(int i=0;i<n;i++)for(int m=0;m<n;m++){double r=R[i];P[i][m]=p[i][m]+ball(min(2.,m*r));Q[i][m]=q[i][m]+ball(m*(double)m*r);W[i][m]=w[i][m]+ball((double)m*m*m*r);
  double M=m;auto cl=[](I&x,double B){x.l=min(x.l,B);x.h=min(x.h,B);};cl(P[i][m],1);cl(Q[i][m],M);cl(W[i][m],M*M);}
 for(double eps:{0.,.05,.2,.7}){
  double B[9][9];for(int i=0;i<n;i++)for(int j=0;j<=i;j++){double s=0;for(int k=0;k<n;k++)s+=V[i][k]*V[j][k]/max(ev[k]+eps,.01);B[i][j]=B[j][i]=s;}
  // F=2trB - sum_m w_m |B v_m|^2
  I F(0);for(int i=0;i<n;i++)F=F+I(2)*I(B[i][i]);
  I Bv[9][9];for(int m=0;m<n;m++){I s(0);for(int i=0;i<n;i++){I t(0);for(int j=0;j<n;j++)t=t+I(B[i][j])*p[j][m];Bv[i][m]=t;s=s+t*t;}F=F-I(m+.5)*s;}
  // C v
  I C[9][9];for(int i=0;i<n;i++)for(int j=0;j<=i;j++){I t(0);for(int k=0;k<n;k++)t=t+I(B[i][k])*I(B[k][j]);C[i][j]=C[j][i]=t;}
  double tot=0,s1[9]={0};
  for(int i=1;i<n-1;i++){I g(0);for(int m=0;m<n;m++){I t(0);for(int j=0;j<n;j++)t=t+C[i][j]*p[j][m];g=g+I(2*m+1)*t*q[i][m];}
   s1[i]=mg(g)*R[i];
   for(int j=1;j<n-1;j++){I h(0);for(int m=0;m<n;m++)h=h+I(2*m+1)*Q[i][m]*Q[j][m];h=h*C[i][j];
    double hv;
    if(i==j){for(int m=0;m<n;m++){I t(0);for(int k=0;k<n;k++)t=t+C[i][k]*P[k][m];h=h+I(2*m+1)*t*W[i][m];}hv=max(h.h,0.);}
    else hv=mg(h);
    s1[i]+=.5*hv*R[i]*R[j];}
   tot+=s1[i];}
  double v=-(F.l+tot); // lower bound
  if(v>best){best=v;for(int i=0;i<d;i++)sc[i]=s1[i+1];}
 }return best;}
// Hessian min-eig lower bound on box
typedef I M[9][9];
void mul(const M a,const M b,M c){static M t;for(int i=0;i<n;i++)for(int j=0;j<n;j++){I s(0);for(int k=0;k<n;k++)s=s+a[i][k]*b[k][j];t[i][j]=s;}for(int i=0;i<n;i++)for(int j=0;j<n;j++)c[i][j]=t[i][j];}
double hess(const Box&b){
 I p[9][9],q[9][9],w[9][9],P[9][9],Q[9][9],W[9][9];double R[9]={0};
 for(int i=0;i<n;i++){double c=0;int e=i==0?1:i==n-1?2:0;if(!e){c=(b.lo[i-1]+b.hi[i-1])*.5;R[i]=max(b.hi[i-1]-c,b.hi[i-1]*0+ -(b.lo[i-1]-c));R[i]=nextafter(R[i],9);}
  leg(c,p[i],q[i],w[i],e);double r=R[i];
  for(int m=0;m<n;m++){double M1=m,m2=M1*M1,m3=m2*M1;W[i][m]=w[i][m]+ball(m3*r);Q[i][m]=q[i][m]+ball(mg(W[i][m])*r);P[i][m]=p[i][m]+ball(mg(Q[i][m])*r);}}
 static M K,RR,G[5],T,Z,RG[5],R2;double A[9][9],V[9][9],ev[9],B[9][9];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){I s(0);double a=0;for(int m=0;m<n;m++){s=s+I(m+.5)*P[i][m]*P[j][m];a+=(m+.5)*p[i][m].h*p[j][m].h;}K[i][j]=s;A[i][j]=a;}
 jac(A,V,ev);for(int i=0;i<n;i++)for(int j=0;j<=i;j++){double s=0;for(int k=0;k<n;k++)s+=V[i][k]*V[j][k]/ev[k];B[i][j]=B[j][i]=s;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)Z[i][j]=I(B[i][j]);
 mul(Z,K,T);double qn=0,mb=0;for(int i=0;i<n;i++){double s=0;for(int j=0;j<n;j++){T[i][j]=I(i==j)-T[i][j];s+=mg(T[i][j]);mb=max(mb,fabs(B[i][j]));}qn=max(qn,s);}
 if(qn>.5)return -1;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){double s=0;for(int k=0;k<n;k++)s+=mg(T[i][k])*fabs(B[k][j]);s+=2*qn*qn*mb;RR[i][j]=I(B[i][j])+ball(s);}
 mul(RR,RR,R2);
 for(int a=0;a<d;a++){for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[a][i][j]=I(0);
  for(int j=0;j<n;j++){I s(0);for(int m=0;m<n;m++)s=s+I(m+.5)*Q[a+1][m]*P[j][m];if(j==a+1)G[a][j][j]=I(2)*s;else G[a][a+1][j]=G[a][j][a+1]=s;}
  mul(RR,G[a],RG[a]);}
 double c[9][9]={{0}},rad=0;
 for(int a=0;a<d;a++){double rs=0;mul(RG[a],RR,Z);for(int e=0;e<d;e++){I h(0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)h=h+RG[e][i][j]*Z[j][i];h=I(2)*h;
   I s(0);for(int m=0;m<n;m++)s=s+I(2*m+1)*Q[a+1][m]*Q[e+1][m];h=h-R2[a+1][e+1]*s;
   if(a==e)for(int j=0;j<n;j++){I z(0);for(int m=0;m<n;m++)z=z+I(2*m+1)*W[a+1][m]*P[j][m];h=h-R2[a+1][j]*z;}
   c[a][e]=(h.h-h.l)/2;rs+=(h.h+h.l)/2+1e-15;}rad=max(rad,rs);}
 for(int a=0;a<d;a++)for(int e=0;e<a;e++){double z=(c[a][e]+c[e][a])/2;rad+=fabs(c[a][e]-c[e][a]);c[a][e]=c[e][a]=z;}
 int N=n;n=d;jac(c,V,ev);n=N;double mn=1e9;for(int i=0;i<d;i++)mn=min(mn,ev[i]);return mn-rad-1e-9;}
int main(int ac,char**av){fesetround(FE_UPWARD);n=atoi(av[1]);d=n-2;double r0=atof(av[2]),thr=atof(av[3]);double st[5];for(int i=0;i<d;i++)st[i]=atof(av[4+i]);
 // sanity of lower-bound code at tiny box round star
 Box z;double sc[9];for(int i=0;i<d;i++)z.lo[i]=z.hi[i]=st[i];printf("bound at star %.13f  hess eig %.6f\n",lower(z,sc),hess(z));
 vector<Box>S;Box b;for(int i=0;i<d;i++){b.lo[i]=0;b.hi[i]=PIU;}S.push_back(b);long tot=0;double mw=9;
 while(!S.empty()){b=S.back();S.pop_back();bool sk=false;for(int i=0;i+1<d;i++)if(b.lo[i]>b.hi[i+1])sk=true;
  double sl=0;for(int i=0;i<d;i++)sl+=-b.lo[i];if(-sl>d*PIU/2+1e-9)sk=true;
  bool in=true;for(int i=0;i<d;i++)if(b.lo[i]<st[i]-r0||b.hi[i]>st[i]+r0-1e-15)in=false;if(sk||in)continue;
  tot++;double v=lower(b,sc);if(v>thr)continue;int j=0;for(int i=1;i<d;i++)if(sc[i]>sc[j])j=i;
  double m=(b.lo[j]+b.hi[j])/2;mw=min(mw,b.hi[j]-b.lo[j]);if(b.hi[j]-b.lo[j]<1e-7){puts("FAIL tiny");return 1;}
  Box c=b;c.lo[j]=m;b.hi[j]=m;S.push_back(b);S.push_back(c);if(tot>300000000){puts("FAIL count");return 1;}}
 printf("n=%d outside cube excluded, boxes %ld minwidth %g\n",n,tot,mw);fflush(stdout);
 for(int i=0;i<d;i++){b.lo[i]=st[i]-r0-1e-12;b.hi[i]=st[i]+r0+1e-12;}S.push_back(b);tot=0;double mn=1e9;
 while(!S.empty()){b=S.back();S.pop_back();tot++;double e=hess(b);if(e>0){mn=min(mn,e);continue;}
  int j=0;for(int i=1;i<d;i++)if(b.hi[i]-b.lo[i]>b.hi[j]-b.lo[j])j=i;double m=(b.lo[j]+b.hi[j])/2;if(b.hi[j]-b.lo[j]<1e-6){puts("FAIL hess");return 1;}
  Box c=b;c.lo[j]=m;b.hi[j]=m;S.push_back(b);S.push_back(c);}
 printf("n=%d Hessian PD on cube, boxes %ld, min eig > %g\n",n,tot,mn);}
