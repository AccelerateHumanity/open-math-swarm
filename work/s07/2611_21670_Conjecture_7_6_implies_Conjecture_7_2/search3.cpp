// index set A x B x C; cells U_x (size p), V_x (size q); distinct cells joined by unions of the 7 relations; cross relation from a list.
// inside cells: W as in search2.  Args: Nmin Nmax Smax tol fullcross
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std;
struct W{int ty,t;double deg;int k;double ev[3],mu[3];};
vector<W> cells(int p){vector<W> r;for(int t=1;t<=p;t++)if(p%t==0){int s=p/t;
  W w={0,t,t-1.,2,{(double)t,0},{(double)s*(t-1),(double)s-1}};r.push_back(w);
  if(p>1){W z=w;z.ty=1;z.deg=p-1-w.deg;for(int i=0;i<z.k;i++)z.ev[i]=p-w.ev[i];r.push_back(z);}
  if(t>1&&t<=s){W x={2,t,t+s-2.,3,{(double)t,(double)s,(double)t+s},{t-1.,s-1.,(t-1.)*(s-1.)}};r.push_back(x);
   W z=x;z.ty=3;z.deg=p-1-x.deg;for(int i=0;i<3;i++)z.ev[i]=p-x.ev[i];r.push_back(z);}}
 return r;}
struct C{double d,m[8],T,T2;int X,ty,t;};
int main(int c,char**v){int N0=atoi(v[1]),N1=atoi(v[2]),S=atoi(v[3]);double tol=atof(v[4]);int full=atoi(v[5]);long good=0,all=0;
 vector<vector<W>> cw(S+1);for(int p=1;p<=S;p++)cw[p]=cells(p);
 for(int N=N0;N<=N1;N++)for(int a=1;a*a*a<=N;a++){if(N%a)continue;for(int b=a;a*b*b<=N;b++){if(N%(a*b))continue;int cc=N/a/b;
  if(a==1&&b>1&&0)continue;int sz[3]={a,b,cc};double f[8],R[8][8];int rmask=0;
  for(int t=0;t<8;t++){f[t]=1;for(int i=0;i<3;i++)if(t>>i&1)f[t]*=sz[i]-1;bool ok=true;
   for(int i=0;i<3;i++)if((t>>i&1)&&sz[i]==1)ok=false;if(ok)rmask|=1<<t;
   for(int r=0;r<8;r++){R[t][r]=1;for(int i=0;i<3;i++)if(r>>i&1)R[t][r]*=(t>>i&1)?-1:sz[i]-1;}}
  int tl[8],nt=0;for(int t=1;t<8;t++)if(f[t]>0)tl[nt++]=t;
  vector<int> cr={1};if(full)for(int x=2;x<256;x++)if(!(x&~rmask)){double w=0;for(int r=0;r<8;r++)if(x>>r&1)w+=R[0][r];if(w<=full)cr.push_back(x);}
  for(int x:cr){double ct[8];for(int t=0;t<8;t++){ct[t]=0;for(int r=0;r<8;r++)if(x>>r&1)ct[t]+=R[t][r];}
  for(int s=2;s<=S;s++)for(int p=1;2*p<=s;p++){int q=s-p;vector<C> L[2];
   for(int side=0;side<2;side++){int k=side?q:p,o=side?p:q;
    for(int X=0;X<256;X+=2){if(X&~rmask)continue;double out=ct[0]*o,e[8];
     for(int t=0;t<8;t++){e[t]=0;for(int r=1;r<8;r++)if(X>>r&1)e[t]+=R[t][r]*k;}
     out+=e[0];
     for(auto&w:cw[k]){C z;z.X=X;z.ty=w.ty;z.t=w.t;z.d=out+w.deg;z.T=z.T2=0;
      for(int i=0;i<w.k;i++){double h=w.ev[i]+out;z.T+=N*w.mu[i]/h;z.T2+=N*w.mu[i]/h/h;}
      for(int t=0;t<8;t++)z.m[t]=out-e[t];L[side].push_back(z);}}}
   double w0=ct[0]*s;
   for(auto&u:L[0])for(auto&w:L[1]){if(u.d==w.d)continue;
     double Qu=u.T+q/(s*w0),Qw=w.T+p/(s*w0),Su=u.T2+q/(s*w0*w0),Sw=w.T2+p/(s*w0*w0);bool ok=true;
     for(int j=0;j<nt;j++){int t=tl[j];double c2=ct[t]*ct[t]*p*q,D=u.m[t]*w.m[t]-c2;if(D<1e-9){ok=false;break;}
       double i=f[t]/D;Qu+=i*w.m[t];Qw+=i*u.m[t];i/=D;Su+=i*(w.m[t]*w.m[t]+c2);Sw+=i*(u.m[t]*u.m[t]+c2);}
     if(!ok)continue;Qu/=p;Qw/=q;if(fabs(Qu-Qw)>tol*Qu)continue;Su/=p;Sw/=q;all++;
     double df=(Su-Sw)/Su;
     if((u.d<w.d)?df>-1e-9:df<1e-9){good++;printf("CE n=%d %d %d %d p=%d q=%d cross=%d U=%d/%d/%d V=%d/%d/%d du=%g dv=%g rel=%g Qdiff=%.2e\n",N*s,a,b,cc,p,q,x,u.X,u.ty,u.t,w.X,w.ty,w.t,u.d,w.d,df,(Qu-Qw)/Qu);fflush(stdout);}
   }}}}}
 printf("N %d..%d s<=%d nonregular RR (labelled) %ld, counterexamples %ld\n",N0,N1,S,all,good);}
