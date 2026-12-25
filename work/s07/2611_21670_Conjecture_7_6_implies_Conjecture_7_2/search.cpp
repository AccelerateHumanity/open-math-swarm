// U = A x B x [p], V = A x B x [q]; all relations are unions of orbitals of S_A x S_B x S_P (S_Q).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std;
struct C{double d,m[4],T,T2;int cfg;bool ok;};
int main(int c,char**v){int N0=atoi(v[1]),N1=atoi(v[2]);long good=0,all=0;
for(int n=N0;n<=N1;n++)for(int a=1;a<=n;a++)for(int b=a;a*b*2<=n;b++){if(n%(a*b))continue;int s=n/(a*b);
 double f[4]={1,a-1.,b-1.,(a-1.)*(b-1.)};
 double ra[2][2]={{1,a-1.},{1,-1}},rb[2][2]={{1,b-1.},{1,-1}};double R[4][4];
 for(int t=0;t<4;t++)for(int r=0;r<4;r++)R[t][r]=ra[t&1][r&1]*rb[t>>1][r>>1];
 int rmask=0;for(int r=0;r<4;r++)if((!(r&1)||a>1)&&(!(r>>1)||b>1))rmask|=1<<r;
 for(int p=1;2*p<=s;p++){int q=s-p;
  for(int x=1;x<16;x++){if(x&~rmask)continue;double ct[4];for(int t=0;t<4;t++){ct[t]=0;for(int r=0;r<4;r++)if(x>>r&1)ct[t]+=R[t][r];}
   vector<C> L[2];
   for(int side=0;side<2;side++){int k=side?q:p,o=side?p:q;
    for(int cfg=0;cfg<256;cfg+=2){int X=cfg&15,Y=cfg>>4;if((X|Y)&~rmask)continue;if(k==1&&Y)continue;
     C z;z.cfg=cfg;z.d=ct[0]*o;for(int r=0;r<4;r++)z.d+=R[0][r]*((X>>r&1)+(Y>>r&1)*(k-1));
     z.T=z.T2=0;z.ok=true;
     for(int t=0;t<4;t++){double e=0,g=0;for(int r=0;r<4;r++){e+=R[t][r]*((X>>r&1)+(Y>>r&1)*(k-1.));g+=R[t][r]*((X>>r&1)-(Y>>r&1));}
      z.m[t]=z.d-e;if(k>1&&f[t]>0){double h=z.d-g;if(h<1e-9){z.ok=false;break;}z.T+=f[t]*(k-1)/h;z.T2+=f[t]*(k-1)/h/h;}}
     if(z.ok)L[side].push_back(z);}}
   double w0=ct[0]*s;
   for(auto&u:L[0])for(auto&w:L[1]){if(u.d==w.d)continue;
     double Qu=u.T+q/(s*w0),Qw=w.T+p/(s*w0),Su=u.T2+q/(s*w0*w0),Sw=w.T2+p/(s*w0*w0);bool ok=true;
     for(int t=1;t<4;t++)if(f[t]>0){double c2=ct[t]*ct[t]*p*q,D=u.m[t]*w.m[t]-c2;if(D<1e-9){ok=false;break;}
       double i=f[t]/D;Qu+=i*w.m[t];Qw+=i*u.m[t];i/=D;Su+=i*(w.m[t]*w.m[t]+c2);Sw+=i*(u.m[t]*u.m[t]+c2);}
     if(!ok)continue;Qu/=p;Qw/=q;if(fabs(Qu-Qw)>1e-11*Qu)continue;Su/=p;Sw/=q;all++;
     double df=(Su-Sw)/Su;
     if((u.d<w.d)?df>-1e-9:df<1e-9){good++;printf("CE n=%d a=%d b=%d p=%d q=%d cross=%d U=%d V=%d du=%g dv=%g rel=%g\n",n,a,b,p,q,x,u.cfg,w.cfg,u.d,w.d,df);fflush(stdout);}
   }}}}
 printf("n %d..%d nonregular RR (labelled) %ld, counterexamples %ld\n",N0,N1,all,good);}
