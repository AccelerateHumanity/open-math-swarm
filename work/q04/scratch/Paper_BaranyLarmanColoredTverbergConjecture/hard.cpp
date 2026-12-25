// hard.cpp: hill-climb on mean log(iterations of the annealing finder). Shared routines from search.cpp: minimise the number (r<=4: exact; else sampled)
// of rainbow partitions whose r tetrahedra share a point; when no sample hits, call an annealing finder.
#include <bits/stdc++.h>
using namespace std; typedef double D; mt19937_64 R; 
D U(){return (R()>>11)*0x1p-53;} D G(){static normal_distribution<D> n;return n(R);} 
int r; struct P{D v[3];}; typedef vector<P> C; // index c*r+i
struct H{D a[3],b;}; // a.x<=b
const D BIG=1e4,EP=1e-11;
bool lp1(const D(*h)[2],int n,D c,D&x){D lo=-BIG,hi=BIG;for(int i=0;i<n;i++){D a=h[i][0],b=h[i][1];if(fabs(a)<1e-13){if(b<-EP)return 0;}else if(a>0)hi=min(hi,b/a);else lo=max(lo,b/a);}
 if(lo>hi+EP)return 0;x=c>0?hi:lo;return 1;}
bool lp2(const D(*h)[3],int n,const D*c,D*x){x[0]=c[0]>0?BIG:-BIG;x[1]=c[1]>0?BIG:-BIG;D g[80][2];
 for(int i=0;i<n;i++){if(h[i][0]*x[0]+h[i][1]*x[1]<=h[i][2]+EP)continue;int k=fabs(h[i][0])>fabs(h[i][1])?0:1,j=1-k;if(fabs(h[i][k])<1e-13)return 0;
  D q=h[i][j]/h[i][k],s=h[i][2]/h[i][k];int m=0;for(int t=0;t<i;t++){g[m][0]=h[t][j]-h[t][k]*q;g[m++][1]=h[t][2]-h[t][k]*s;}
  g[m][0]=-q;g[m++][1]=BIG-s;g[m][0]=q;g[m++][1]=BIG+s;D y;if(!lp1(g,m,c[j]-c[k]*q,y))return 0;x[j]=y;x[k]=s-q*y;}return 1;}
bool lp3(const H*h,int n){D c[3]={.31,.77,-.53},x[3]={BIG,BIG,-BIG};D g[80][3];
 for(int i=0;i<n;i++){const D*a=h[i].a;if(a[0]*x[0]+a[1]*x[1]+a[2]*x[2]<=h[i].b+EP)continue;int k=0;for(int j=1;j<3;j++)if(fabs(a[j])>fabs(a[k]))k=j;int j0=k==0,j1=3-k-j0;
  D q0=a[j0]/a[k],q1=a[j1]/a[k],s=h[i].b/a[k];int m=0;for(int t=0;t<i;t++){const D*e=h[t].a;g[m][0]=e[j0]-e[k]*q0;g[m][1]=e[j1]-e[k]*q1;g[m++][2]=h[t].b-e[k]*s;}
  D cc[2]={c[j0]-c[k]*q0,c[j1]-c[k]*q1},y[2];if(!lp2(g,m,cc,y))return 0;x[j0]=y[0];x[j1]=y[1];x[k]=s-q0*y[0]-q1*y[1];}return 1;}
bool tet(const P*p[4],H*o){for(int f=0;f<4;f++){const D*a=p[(f+1)%4]->v,*b=p[(f+2)%4]->v,*c=p[(f+3)%4]->v,*d=p[f]->v;D u[3],w[3],n[3];for(int i=0;i<3;i++)u[i]=b[i]-a[i],w[i]=c[i]-a[i];
 n[0]=u[1]*w[2]-u[2]*w[1];n[1]=u[2]*w[0]-u[0]*w[2];n[2]=u[0]*w[1]-u[1]*w[0];D l=sqrt(n[0]*n[0]+n[1]*n[1]+n[2]*n[2]);if(l<1e-14)return 0;D s=0;for(int i=0;i<3;i++){n[i]/=l;s+=n[i]*(d[i]-a[i]);}
 if(s>0)for(int i=0;i<3;i++)n[i]=-n[i];o[f].b=0;for(int i=0;i<3;i++){o[f].a[i]=n[i];o[f].b+=n[i]*a[i];}}return 1;}
bool good(const C&c,int s[4][16]){H h[64],q[64];for(int j=0;j<r;j++){const P*p[4];for(int k=0;k<4;k++)p[k]=&c[k*r+s[k][j]];if(!tet(p,h+4*j))return 1;}
 int n=4*r;for(int i=0;i<n;i++)q[i]=h[(i*5+3)%n];/*5 coprime unless 5|r*/if(r%5==0)copy(h,h+n,q);return lp3(q,n);}
D score(const C&c,int S){int s[4][16];for(auto&x:s)iota(x,x+r,0);long g=0,t=0;
 if(r<=4){do{do{do{g+=good(c,s);t++;}while(next_permutation(s[3],s[3]+r));}while(next_permutation(s[2],s[2]+r));}while(next_permutation(s[1],s[1]+r));return (D)g/t;}
 for(;t<S;t++){for(int k=1;k<4;k++)for(int i=r-1;i;i--)swap(s[k][i],s[k][R()%(i+1)]);g+=good(c,s);}return (D)g/t;}
D viol(const C&c,int s[4][16],int j,const D*x){const D*p[4];for(int k=0;k<4;k++)p[k]=c[k*r+s[k][j]].v;auto det=[&](const D*a,const D*b,const D*e,const D*f){D u[3],v[3],w[3];for(int i=0;i<3;i++)u[i]=b[i]-a[i],v[i]=e[i]-a[i],w[i]=f[i]-a[i];return u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0]);};
 D V=det(p[0],p[1],p[2],p[3]);if(fabs(V)<1e-18)return 5;D m=0;for(int k=0;k<4;k++){const D*q[4]={p[0],p[1],p[2],p[3]};q[k]=x;m+=max(0.,-det(q[0],q[1],q[2],q[3])/V);}return m/(1+m);}
// annealing finder: returns iterations used or -1
long finder(const C&c,long maxit){long it=0;while(it<maxit){int s[4][16];for(auto&x:s){iota(x,x+r,0);shuffle(x,x+r,R);}D x[3]={0,0,0};D w=0;for(auto&p:c){D z=U();z*=z;w+=z;for(int i=0;i<3;i++)x[i]+=z*p.v[i];}for(D&y:x)y/=w;
  D e[16],E=0;for(int j=0;j<r;j++)E+=e[j]=viol(c,s,j,x);const int N=60000;for(int n=0;n<N;n++,it++){D T=.25*pow(.02,(D)n/N);if(U()<.15){D sc=pow(10,-3*U()),y[3];const P&p=c[R()%c.size()];bool tow=U()<.5;for(int i=0;i<3;i++)y[i]=tow?x[i]+(p.v[i]-x[i])*sc*(U()<.5?1:-1):x[i]+sc*G();if(tow){D z=sc;for(int i=0;i<3;i++)y[i]=x[i]+(p.v[i]-x[i])*z;}
    D f[16],F=0;for(int j=0;j<r;j++)F+=f[j]=viol(c,s,j,y);if(F<=E||U()<exp((E-F)/T)){copy(f,f+r,e);copy(y,y+3,x);E=F;}}
   else{int k=R()%4,a=R()%r,b=R()%r;if(a==b)continue;swap(s[k][a],s[k][b]);D fa=viol(c,s,a,x),fb=viol(c,s,b,x),d=fa+fb-e[a]-e[b];if(d<=0||U()<exp(-d/T)){e[a]=fa;e[b]=fb;E+=d;}else swap(s[k][a],s[k][b]);}
   if(E<.05||n%2000==1999){if(good(c,s))return it+1;}}}return -1;}
void mut(C&c){int n=1+(R()%3==0)+(R()%5==0);while(n--){P&p=c[R()%c.size()];D z=U();if(z<.5){D s=pow(10,-3*U());for(D&y:p.v)y+=s*G();}else if(z<.75){const P q=c[R()%c.size()];D s=pow(10,-3*U());for(int i=0;i<3;i++)p.v[i]=q.v[i]+s*G();}else if(z<.95){const P a=c[R()%c.size()],b=c[R()%c.size()];D t=U()*2-.5,s=.1*pow(10,-2*U());for(int i=0;i<3;i++)p.v[i]=a.v[i]+t*(b.v[i]-a.v[i])+s*G();}else for(D&y:p.v)y*=1.5;for(D&y:p.v)y=max(-20.,min(20.,y));}}

D hard(const C&c,int m,long cap){D t=0;for(int i=0;i<m;i++){long f=finder(c,cap);t+=log((D)(f<0?cap:f));}return t/m;}
int main(int,char**v){r=atoi(v[1]);D secs=atof(v[2]);R.seed(atoi(v[3]));int restarts=atoi(v[4]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
 for(int run=0;run<restarts;run++){C c(4*r);for(auto&p:c)for(D&y:p.v)y=G();D s=hard(c,16,2000000),s0=s;long steps=0;
  while(el()<secs*(run+1)/restarts){C n=c;mut(n);steps++;if(hard(n,4,2000000)<s-.3*U())continue;D q=hard(n,16,2000000);if(q>s-.05*U()){c=n;s=q;}}
  long f=finder(c,500000000);printf("%s r=%d run=%d steps=%ld geomean-iters start=%.0f end=%.0f recheck=%.0f final-finder=%ld\n",f<0?"CANDIDATE":"found",r,run,steps,exp(s0),exp(s),exp(hard(c,32,2000000)),f);
  for(auto&p:c)printf("(%.17g,%.17g,%.17g)",p.v[0],p.v[1],p.v[2]);puts("");fflush(stdout);}}
