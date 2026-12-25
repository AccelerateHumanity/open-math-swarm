// cells U_x (size p), V_x (size q), x in A x B; distinct cells fully joined or not according to relation;
// inside each cell a regular graph W: type0 = union of cliques K_t, type1 = complement of it, type2 = K_t box K_{p/t}, type3 = its complement
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std;
struct C{double d,m[4],T,T2;int X,ty,t;};
struct W{int ty,t;double deg;int k;double ev[3],mu[3];}; // nonconstant Laplacian spectrum
vector<W> cells(int p){vector<W> r;for(int t=1;t<=p;t++)if(p%t==0){int s=p/t;
  W w={0,t,t-1.,2,{(double)t,0},{(double)s*(t-1),(double)s-1}};r.push_back(w);
  if(p>1){W z=w;z.ty=1;z.deg=p-1-w.deg;for(int i=0;i<z.k;i++)z.ev[i]=p-w.ev[i];r.push_back(z);}
  if(t>1&&t<=s){W x={2,t,t+s-2.,3,{(double)t,(double)s,(double)t+s},{t-1.,s-1.,(t-1.)*(s-1.)}};r.push_back(x);
   W z=x;z.ty=3;z.deg=p-1-x.deg;for(int i=0;i<3;i++)z.ev[i]=p-x.ev[i];r.push_back(z);}}
 return r;}
int main(int c,char**v){int AB0=atoi(v[1]),AB1=atoi(v[2]),S=atoi(v[3]);long good=0,all=0;
 vector<vector<W>> cw(S+1);for(int p=1;p<=S;p++)cw[p]=cells(p);
for(int ab=AB0;ab<=AB1;ab++)for(int a=1;a<=ab;a++){if(ab%a)continue;int b=ab/a;if(b<a)continue;
 double f[4]={1,a-1.,b-1.,(a-1.)*(b-1.)};
 double ra[2][2]={{1,a-1.},{1,-1}},rb[2][2]={{1,b-1.},{1,-1}};double R[4][4];
 for(int t=0;t<4;t++)for(int r=0;r<4;r++)R[t][r]=ra[t&1][r&1]*rb[t>>1][r>>1];
 int rmask=0;for(int r=0;r<4;r++)if((!(r&1)||a>1)&&(!(r>>1)||b>1))rmask|=1<<r;
 for(int x=1;x<16;x++){if(x&~rmask)continue;double ct[4];for(int t=0;t<4;t++){ct[t]=0;for(int r=0;r<4;r++)if(x>>r&1)ct[t]+=R[t][r];}
 for(int s=2;s<=S;s++)for(int p=1;2*p<=s;p++){int q=s-p;vector<C> L[2];
   for(int side=0;side<2;side++){int k=side?q:p,o=side?p:q;
    for(int X=0;X<16;X+=2){if(X&~rmask)continue;double out=ct[0]*o,e[4];for(int t=0;t<4;t++){e[t]=0;for(int r=1;r<4;r++)if(X>>r&1)e[t]+=R[t][r]*k;}
     out+=e[0];
     for(auto&w:cw[k]){C z;z.X=X;z.ty=w.ty;z.t=w.t;z.d=out+w.deg;z.T=z.T2=0;
      for(int i=0;i<w.k;i++){double h=w.ev[i]+out;z.T+=ab*w.mu[i]/h;z.T2+=ab*w.mu[i]/h/h;}
      for(int t=0;t<4;t++)z.m[t]=out-e[t];L[side].push_back(z);}}}
   double w0=ct[0]*s;
   for(auto&u:L[0])for(auto&w:L[1]){if(u.d==w.d)continue;
     double Qu=u.T+q/(s*w0),Qw=w.T+p/(s*w0),Su=u.T2+q/(s*w0*w0),Sw=w.T2+p/(s*w0*w0);bool ok=true;
     for(int t=1;t<4;t++)if(f[t]>0){double c2=ct[t]*ct[t]*p*q,D=u.m[t]*w.m[t]-c2;if(D<1e-9){ok=false;break;}
       double i=f[t]/D;Qu+=i*w.m[t];Qw+=i*u.m[t];i/=D;Su+=i*(w.m[t]*w.m[t]+c2);Sw+=i*(u.m[t]*u.m[t]+c2);}
     if(!ok)continue;Qu/=p;Qw/=q;if(fabs(Qu-Qw)>1e-12*Qu)continue;Su/=p;Sw/=q;all++;
     double df=(Su-Sw)/Su;
     if((u.d<w.d)?df>-1e-9:df<1e-9){good++;printf("CE n=%d a=%d b=%d p=%d q=%d cross=%d U=%d/%d/%d V=%d/%d/%d du=%g dv=%g rel=%g\n",ab*s,a,b,p,q,x,u.X,u.ty,u.t,w.X,w.ty,w.t,u.d,w.d,df);fflush(stdout);}
   }}}}
 printf("ab %d..%d s<=%d nonregular RR (labelled) %ld, counterexamples %ld\n",AB0,AB1,S,all,good);}
