// usage: search n m margin runs iterations seed [p]   (p: start from flat "pancake" configurations; keep m small, m<=9)
// maximise dist(x,A(n))/d(A) over m-point sets A in R^n (n=2,3) and x in K=conv A,
// subject to x not in a/n+(1-1/n)K for all a (the only case not covered by the known argument), with margin mar*d(A).
// d(A) is exact: max of dist(.,A) over intersections of faces of K with bisectors.
#include <bits/stdc++.h>
using namespace std; typedef array<double,3> V;
int n,m; double mar;
V operator-(V a,V b){return{a[0]-b[0],a[1]-b[1],a[2]-b[2]};} V operator+(V a,V b){return{a[0]+b[0],a[1]+b[1],a[2]+b[2]};}
V operator*(double t,V a){return{t*a[0],t*a[1],t*a[2]};} double dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V cr(V a,V b){return{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct H{V u;double h;vector<int> v;}; // <u,.><=h
bool solve(V r1,double b1,V r2,double b2,V r3,double b3,V&o){V c=cr(r2,r3);double D=dot(r1,c);if(fabs(D)<1e-10)return false;
 o=(1/D)*(b1*c+b2*cr(r3,r1)+b3*cr(r1,r2));return true;}
void hull(const vector<V>&A,vector<H>&F){F.clear();
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=(n==3?j+1:0);k<(n==3?m:1);k++){
  V e=A[j]-A[i];V u=n==3?cr(e,A[k]-A[i]):V{e[1],-e[0],0};double l=sqrt(dot(u,u));if(l<1e-7)continue;u=(1/l)*u;double h=dot(u,A[i]);
  int p=0,q=0;for(int t=0;t<m;t++){double z=dot(u,A[t])-h;if(z>1e-9)p++;if(z<-1e-9)q++;}
  if(p&&q)continue;if(p){u=-1.0*u;h=-h;}vector<int>v={i,j};if(n==3)v.push_back(k);F.push_back({u,h,v});}}
double dout(const vector<H>&F,V x){double r=-1e9;for(auto&f:F)r=max(r,dot(f.u,x)-f.h);return r;}
double dA(const vector<V>&A,const vector<H>&F){double best=0;V o;
 auto tr=[&](V p){if(dout(F,p)>1e-9)return;double r=1e18;for(auto&a:A)r=min(r,dot(p-a,p-a));best=max(best,r);};
 auto bis=[&](int i,int j,V&r,double&b){r=A[j]-A[i];b=(dot(A[j],A[j])-dot(A[i],A[i]))/2;};
 V ez={0,0,1};
 if(n==2){for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){V r;double b;bis(i,j,r,b);
   for(int k=j+1;k<m;k++){V s;double c;bis(i,k,s,c);if(solve(r,b,s,c,ez,0,o))tr(o);}
   for(auto&f:F)if(solve(r,b,f.u,f.h,ez,0,o))tr(o);}}
 else for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){V r;double b;bis(i,j,r,b);
   for(int k=j+1;k<m;k++){V s;double c;bis(i,k,s,c);
     for(int l=k+1;l<m;l++){V t;double d;bis(i,l,t,d);if(solve(r,b,s,c,t,d,o))tr(o);}
     for(auto&f:F)if(solve(r,b,s,c,f.u,f.h,o))tr(o);}
   for(auto&f:F)for(int e=0;e<3;e++){V p=A[f.v[e]],q=A[f.v[(e+1)%3]]-A[f.v[e]];double z=dot(r,q);if(fabs(z)<1e-10)continue;tr(p+((b-dot(r,p))/z)*q);}}
 return sqrt(best);}
double obj(const vector<V>&P,bool pr=false){vector<V>A(P.begin(),P.begin()+m);V x={0,0,0};{double S=0;for(int i=0;i<m;i++){double w=P[m+i/3][i%3];w*=w;S+=w;x=x+w*A[i];}x=(1/S)*x;}vector<H>F;hull(A,F);if(F.size()<(size_t)n+1)return -9;
 double d=dA(A,F);if(d<1e-6)return -9;double pen=max(0.,dout(F,x)/d);
 for(auto&a:A){V y=(1.0/(n-1))*((double)n*x-a);pen+=max(0.,mar-dout(F,y)/d);}
 double r=1e18;for(int i=0;i<m;i++)for(int j=i;j<m;j++){if(n==2){V z=0.5*(A[i]+A[j])-x;r=min(r,dot(z,z));}
  else for(int k=j;k<m;k++){V z=(1/3.)*(A[i]+A[j]+A[k])-x;r=min(r,dot(z,z));}}
 return sqrt(r)/d-3*pen;}
int main(int argc,char**v){n=atoi(v[1]);m=atoi(v[2]);mar=atof(v[3]);int runs=atoi(v[4]),it=atoi(v[5]);mt19937_64 g(atoi(v[6]));normal_distribution<double>N;uniform_real_distribution<double>U;
 double gb=-9;vector<double>all;for(int R=0;R<runs;R++){vector<V>P(m+3);V sc={exp(1.0*N(g)),exp(1.0*N(g)),1};for(auto&p:P)for(int t=0;t<n;t++)p[t]=N(g)*sc[t];for(int a=m;a<m+3;a++)for(int t=0;t<3;t++)P[a][t]=N(g);if(argc>7){double L=exp(2*U(g));for(int a=0;a<m;a++)for(int t=0;t<3;t++)P[a][t]*=(t<2?L:.3);for(int a=0;a<3;a++){P[a]={L*3*cos(2.0944*a)+N(g)*.3,L*3*sin(2.0944*a)+N(g)*.3,0};}for(int a=3;a<m;a++)P[a][2]=-1+.1*N(g);for(int i=0;i<m;i++)P[m+i/3][i%3]=i<3?1+.1*N(g):.2;}
  double f=obj(P),st=.5;vector<V>B=P;double bf=f;
  for(int i=0;i<it;i++){double T=(argc>7?.003:.03)*pow(1e-5,(double)i/it);st=(argc>7?.1:.5)*pow(1e-5,(double)i/it)*exp(N(g));auto Q=P;int w=U(g)<.3?-1:g()%(m+3);
   for(int a=0;a<m+3;a++)if(w<0||a==w)for(int t=0;t<(a<m?n:3);t++)Q[a][t]+=st*N(g);
   double h=obj(Q);if(h>f||U(g)<exp((h-f)/T)){P=Q;f=h;if(f>bf){bf=f;B=P;}}}
  all.push_back(bf);if(bf>gb){gb=bf;printf("run %d best %.7f\n",R,bf);double d;V X={0,0,0};{double S=0;for(int i=0;i<m;i++){double w=B[m+i/3][i%3];w*=w;S+=w;X=X+w*B[i];}X=(1/S)*X;}{vector<V>A(B.begin(),B.begin()+m);vector<H>F;hull(A,F);d=dA(A,F);}
   for(int a=0;a<m;a++){V z=(1/d)*(B[a]-X);printf("  %.5f %.5f %.5f\n",z[0],z[1],z[2]);}fflush(stdout);}}
 sort(all.rbegin(),all.rend());for(int i=0;i<min(8,(int)all.size());i++)printf("%.6f ",all[i]);puts("");}
