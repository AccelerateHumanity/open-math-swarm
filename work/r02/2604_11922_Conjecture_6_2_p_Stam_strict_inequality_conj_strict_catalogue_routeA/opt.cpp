// With F,G,H=Phi^{-1/(p-1)} of f,g,h: minimise log E, E=(H-F-G)(F+G)/(FG); p-Stam <=> E>=0. Reports logE (-1000 = violation). __float128, BFGS.
// usage: opt n p nstarts seed mode ; mode 0 random,1 skew,2 two-block,3 near Hermite-like (uniformish)
#include <quadmath.h>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef __float128 Q; typedef vector<Q> V;
int n; double p; Q lf[80];
V poly(const V&a,int skip=-1){V c(1,1);for(int j=0;j<(int)a.size();j++)if(j!=skip){c.push_back(0);for(int k=c.size()-1;k>0;k--)c[k]-=a[j]*c[k-1];}return c;} // c[k] coeff x^{d-k}
V conv(const V&a,const V&b,int d){V c(d+1,0);for(int k=0;k<=d;k++)for(int i=0;i<=k;i++)c[k]+=a[i]*b[k-i]*lf[d-i]*lf[d-k+i]/(lf[d]*lf[d-k]);return c;}
Q ev(const V&c,Q x){Q s=0;for(Q t:c)s=s*x+t;return s;}
double logPhi(const V&a,vector<double>&g){vector<double>s(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)s[i]+=1/(double)(a[i]-a[j]);
 double P=0;for(double t:s)P+=pow(fabs(t),p);vector<double>w(n);for(int i=0;i<n;i++)w[i]=p*pow(fabs(s[i]),p-1)*(s[i]>0?1:-1)/P;
 g.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){double d=1/(double)(a[i]-a[j]);d*=d;g[i]-=w[i]*d;g[j]+=w[i]*d;}return log(P);}
bool roots(const V&h,const V&a,const V&b,V&r){ // Weyl-type start then Aberth
 r.resize(n);Q ma=0,mb=0;for(int i=0;i<n;i++){ma+=a[i];mb+=b[i];}Q va=0,vb=0;for(int i=0;i<n;i++){Q x=a[i]-ma/n,y=b[i]-mb/n;va+=x*x;vb+=y*y;}
 Q m=(ma+mb)/n; Q sa=sqrtq(va),sb=sqrtq(vb),sh=sqrtq(va+vb);
 for(int i=0;i<n;i++)r[i]=m+((a[i]-ma/n)*sa+(b[i]-mb/n)*sb)/sh;
 V d(n);for(int i=0;i<n;i++)d[i]=h[i]*(n-i);
 for(int it=0;it<200;it++){Q mx=0;for(int i=0;i<n;i++){Q u=ev(h,r[i])/ev(d,r[i]);Q s=0;for(int j=0;j<n;j++)if(j!=i)s+=1/(r[i]-r[j]);Q w=u/(1-u*s);if(isnanq(w))return false;r[i]-=w;mx=max(mx,fabsq(w));}if(mx<sh*1e-20Q)break;if(it==199)return false;}
 sort(r.begin(),r.end());for(int i=1;i<n;i++)if(!(r[i]-r[i-1]>sh*1e-14Q))return false;return true;}
double obj(const vector<double>&x,vector<double>&g,V*A=0,V*B=0,V*C=0){ // x: a0.. log gaps
 V a(n),b(n);a[0]=b[0]=0;for(int i=1;i<n;i++){if(fabs(x[i-1])>25||fabs(x[n-2+i])>25)return 1e9;a[i]=a[i-1]+expq(x[i-1]);b[i]=b[i-1]+expq(x[n-2+i]);}
 {Q u=0,w=0;for(int i=0;i<n;i++){u+=a[i];w+=b[i];}for(int i=0;i<n;i++){a[i]-=u/n;b[i]-=w/n;}}
 V fa=poly(a),fb=poly(b),h=conv(fa,fb,n),c;if(!roots(h,a,b,c))return 1e9;
 vector<double>ga,gb,gc;double la=logPhi(a,ga),lb=logPhi(b,gb),lc=logPhi(c,gc),r=1/(p-1);
 double LF=-r*la,LG=-r*lb,LS=max(LF,LG)+log1p(exp(-fabs(LF-LG))),wf=exp(LF-LS),wg=exp(LG-LS);
 double D=-r*lc-LS;if(!(D>1e-13))return -1e3; // would be a violation or rounding
 double val=(D>50?D:log(expm1(D)))+2*LS-LF-LG;double k=1/(-expm1(-D));
 V da(n),db(n);for(int i=0;i<n;i++){da[i]=fa[i]*(n-i)/n;db[i]=fb[i]*(n-i)/n;}V dh(n);for(int i=0;i<n;i++)dh[i]=h[i]*(n-i);V dc(n);for(int i=0;i<n;i++)dc[i]=ev(dh,c[i]);
 da.resize(n);db.resize(n);vector<double>Ga(n),Gb(n);
 for(int j=0;j<n;j++){V qa=conv(poly(a,j),db,n-1),qb=conv(poly(b,j),da,n-1);double s=0,t=0;for(int i=0;i<n;i++){s+=gc[i]*(double)(ev(qa,c[i])/dc[i]);t+=gc[i]*(double)(ev(qb,c[i])/dc[i]);}
  Ga[j]=-r*k*s-r*ga[j]*(-k*wf+2*wf-1);Gb[j]=-r*k*t-r*gb[j]*(-k*wg+2*wg-1);}
 g.assign(2*n-2,0);double s=0,t=0;for(int i=n-1;i>0;i--){s+=Ga[i];t+=Gb[i];g[i-1]=s*exp(x[i-1]);g[n-2+i]=t*exp(x[n-2+i]);}
 if(A){*A=a;*B=b;*C=c;}return val;}
int grad(){mt19937 R(5);normal_distribution<double>N;vector<double>x(2*n-2),g,h;for(double&t:x)t=N(R)*.5;double f=obj(x,g);for(int i=0;i<2*n-2;i++){auto y=x;y[i]+=1e-5;double u=obj(y,h);y[i]-=2e-5;double w=obj(y,h);printf("%g %g\n",g[i],(u-w)/2e-5);}return 0;}
int main(int c,char**v){n=atoi(v[1]);p=atof(v[2]);int S=atoi(v[3]),seed=atoi(v[4]),mode=atoi(v[5]);int maxit=c>6?atoi(v[6]):400;lf[0]=1;for(int i=1;i<80;i++)lf[i]=lf[i-1]*i;
 if(S==0)return grad();
 mt19937 R(seed);normal_distribution<double>N;uniform_real_distribution<double>U;int m=2*n-2;double gb=1e9;vector<double>bx;vector<double> all;
 for(int st=0;st<S;st++){vector<double>x(m);double sc=N(R)*0.7;double sg=0.2+1.5*U(R);
  double e1=N(R)*2,e2=mode==1?(U(R)<.7?e1:-e1):N(R)*2;int k1=1+R()%(n-1),k2=1+R()%(n-1);
  for(int i=0;i<n-1;i++){double u=(i+.5)/(n-1);x[i]=sg*N(R)*(mode==0);x[n-1+i]=sg*N(R)*(mode==0);
   if(mode==1){x[i]=e1*log(u+.02)+.1*N(R);x[n-1+i]=e2*log(u+.02)+.1*N(R);}
   if(mode==2){x[i]=.3*N(R)+(i+1==k1?2+2*U(R):0);x[n-1+i]=.3*N(R)+(i+1==k2?2+2*U(R):0);}
   if(mode==3){double z=2*u-1;x[i]=-.5*log(1.05-z*z)+.1*N(R);x[n-1+i]=-.5*log(1.05-z*z)+.1*N(R);}}
  for(int i=0;i<n-1;i++)x[n-1+i]+=sc;
  vector<double>g,g2;double f=obj(x,g);if(f>1e8)continue;vector<vector<double>>H(m,vector<double>(m,0));for(int i=0;i<m;i++)H[i][i]=.1;
  int fail=0;for(int it=0;it<maxit;it++){vector<double>d(m,0);double sl=0;for(int i=0;i<m;i++){for(int j=0;j<m;j++)d[i]-=H[i][j]*g[j];sl+=d[i]*g[i];}
   double nd=0;for(double t:d)nd=max(nd,fabs(t));double al=nd>1.5?1.5/nd:1;if(!(sl<0)){for(int i=0;i<m;i++)for(int j=0;j<m;j++)H[i][j]=(i==j)*.05;if(fail++>3)break;continue;}
   vector<double>y(m);double f2=0;int ls=0;for(;ls<30;ls++){for(int i=0;i<m;i++)y[i]=x[i]+al*d[i];f2=obj(y,g2);if(f2<=f+1e-4*al*sl)break;al*=.4;}
   if(ls==30){for(int i=0;i<m;i++)for(int j=0;j<m;j++)H[i][j]=(i==j)*.05;if(fail++>2)break;continue;}
   if(f2<=-1e3){x=y;f=f2;break;}
   vector<double>s(m),q(m),Hq(m,0);double sq=0,qq=0;for(int i=0;i<m;i++){s[i]=y[i]-x[i];q[i]=g2[i]-g[i];sq+=s[i]*q[i];}
   if(sq>1e-18){for(int i=0;i<m;i++){for(int j=0;j<m;j++)Hq[i]+=H[i][j]*q[j];qq+=Hq[i]*q[i];}for(int i=0;i<m;i++)for(int j=0;j<m;j++)H[i][j]+=(1+qq/sq)*s[i]*s[j]/sq-(Hq[i]*s[j]+s[i]*Hq[j])/sq;}
   double df=f-f2;x=y;g=g2;f=f2;if(df<1e-11)break;}
  all.push_back(f);if(f<gb){gb=f;bx=x;}}
 sort(all.begin(),all.end());printf("n=%d p=%g mode=%d min log E=%.10g  next:",n,p,mode,gb);for(int i=1;i<(int)all.size()&&i<6;i++)printf(" %.6g",all[i]);puts("");
 V A,B,C;vector<double>g;if(bx.size()){obj(bx,g,&A,&B,&C);if(A.size()){double s=(double)(A[n-1]-A[0]);printf(" a:");for(Q t:A)printf(" %.6f",(double)t/s);printf("\n b:");for(Q t:B)printf(" %.6f",(double)t/s);puts("");}}}
