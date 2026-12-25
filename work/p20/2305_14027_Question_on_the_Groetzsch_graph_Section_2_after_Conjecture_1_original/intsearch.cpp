// annealing over integer p (|p|<=B) and integer a: minimise the spectral radius of |normalised Gram|; print best + number of nonzero inner products
#include <bits/stdc++.h>
using namespace std; mt19937 r;
struct S{vector<int>W,nb;vector<pair<int,int>>ed;};
double rho(const S&s,const int*p,const int*a,int&nz){double h[7];for(int i=0;i<7;i++){int A=p[s.W[i]]-p[s.nb[i]],B=a[i]-p[s.nb[i]];h[i]=A*A-B*B;if(h[i]<=0){return 60-h[i]*.01;}}
 nz=0;double N[7][7]={};for(auto&e:s.ed){int i=e.first,j=e.second;int d=p[s.W[i]]-p[s.W[j]],c=a[i]-a[j];double g=(h[i]+h[j]-d*d+c*c)/2;if(g!=0)nz++;N[i][j]=N[j][i]=fabs(g)/sqrt(h[i]*h[j]);}
 double x[7];fill(x,x+7,1.);double l=0;for(int t=0;t<40;t++){double y[7],m=0;for(int i=0;i<7;i++){y[i]=x[i];for(int j=0;j<7;j++)y[i]+=N[i][j]*x[j];m=max(m,y[i]);}l=m;for(int i=0;i<7;i++)x[i]=y[i]/m;}return l-1;}
int main(int c,char**v){int B=atoi(v[1]);r.seed(atoi(v[2]));
 S s[2];s[0]={{0,1,3,5,6,7,9},{10,10,10,4,2,8,8},{{3,1},{4,0},{4,3},{5,1},{5,2},{5,4},{6,0},{6,2},{6,3}}};
 s[1]={{0,1,2,3,6,7,10},{9,5,8,9,5,8,4},{{4,0},{4,2},{5,1},{5,3},{5,4},{6,0},{6,1},{6,2},{6,3}}};
 for(int k=0;k<2;k++){double best=1e9;auto t0=time(0);
  while(time(0)-t0<60){int z[18];for(int&x:z)x=(int)(r()%(2*B+1))-B;int nz=0;double f=1e9;auto F=[&](){double q=rho(s[k],z,z+11,nz);return q<1?q*0.3+0.1*nz:q+1;};f=F();
   double T=.5;for(int it=0;it<30000;it++,T*=.9997){int o[2],i[2];int m=1+r()%2;for(int j=0;j<m;j++){i[j]=r()%18;o[j]=z[i[j]];z[i[j]]=r()%2?z[i[j]]+(r()%2?1:-1):(int)(r()%(2*B+1))-B;z[i[j]]=max(-B,min(B,z[i[j]]));}double g=F();if(g<=f||exp((f-g)/T)>(r()%1000000)/1e6)f=g;else for(int j=m;j--;)z[i[j]]=o[j];}
   double q=rho(s[k],z,z+11,nz);if(f<best){best=f;printf("W%d f=%.3f rho=%.4f nz=%d p:",k,f,q,nz);for(int i=0;i<11;i++)printf(" %d",z[i]);printf(" | a:");for(int i=11;i<18;i++)printf(" %d",z[i]);puts("");fflush(stdout);}}}
}
