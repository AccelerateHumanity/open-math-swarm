// Local search for counterexamples to: #(int B cap Z^3) >= vol(B)(1-1/b1)(1-2/b2)(1-3/b3)
// over anti-blocking polytopes B = {x>=0, A x <= 1}, A>=0 (k rows), b sorted desc, b3>=3.
#include <bits/stdc++.h>
using namespace std;
typedef array<double,3> V3;
mt19937_64 rng;
double U(){return uniform_real_distribution<double>(0,1)(rng);}
double N(){return normal_distribution<double>(0,1)(rng);}
struct Res{bool ok; double ratio,vol,rhs; long cnt; double b[3];};
static double det3(double a[3][3]){return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);}
Res eval(const vector<V3>&A, int maxb=40){
  Res R; R.ok=false; int k=A.size();
  double b[3];
  for(int j=0;j<3;j++){double m=0;for(auto&r:A)m=max(m,r[j]); if(m<=0) return R; b[j]=1/m;}
  double bs[3]={b[0],b[1],b[2]}; sort(bs,bs+3,greater<double>());
  if(bs[2]<3||bs[0]>maxb) return R;
  // planes
  vector<V3> P; vector<double> q;
  for(auto&r:A){P.push_back(r);q.push_back(1);}
  for(int j=0;j<3;j++){V3 e={0,0,0};e[j]=-1;P.push_back(e);q.push_back(0);}
  int m=P.size(); vector<V3> verts;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++){
    double M[3][3]; int id[3]={i,j,l};
    for(int a=0;a<3;a++)for(int c=0;c<3;c++)M[a][c]=P[id[a]][c];
    double D=det3(M); if(fabs(D)<1e-13) continue;
    V3 x; for(int c=0;c<3;c++){double Mc[3][3];memcpy(Mc,M,sizeof M);for(int a=0;a<3;a++)Mc[a][c]=q[id[a]];x[c]=det3(Mc)/D;}
    bool f=true; for(int t=0;t<m&&f;t++){double s=P[t][0]*x[0]+P[t][1]*x[1]+P[t][2]*x[2]; if(s>q[t]+1e-9)f=false;}
    if(f) verts.push_back(x);
  }
  double vol=0;
  for(int r=0;r<k;r++){
    vector<V3> F; for(auto&v:verts){double s=A[r][0]*v[0]+A[r][1]*v[1]+A[r][2]*v[2]; if(fabs(s-1)<1e-9)F.push_back(v);}
    if(F.size()<3) continue;
    V3 c={0,0,0}; for(auto&v:F)for(int t=0;t<3;t++)c[t]+=v[t]/F.size();
    V3 n=A[r]; double nn=sqrt(n[0]*n[0]+n[1]*n[1]+n[2]*n[2]);
    // basis in plane
    V3 u; {V3 w=(fabs(n[0])<0.9*nn)?V3{1,0,0}:V3{0,1,0}; u={n[1]*w[2]-n[2]*w[1],n[2]*w[0]-n[0]*w[2],n[0]*w[1]-n[1]*w[0]};}
    double un=sqrt(u[0]*u[0]+u[1]*u[1]+u[2]*u[2]); for(auto&t:u)t/=un;
    V3 v2={n[1]*u[2]-n[2]*u[1],n[2]*u[0]-n[0]*u[2],n[0]*u[1]-n[1]*u[0]}; for(auto&t:v2)t/=nn;
    vector<pair<double,double>> pts; for(auto&v:F){double dx=v[0]-c[0],dy=v[1]-c[1],dz=v[2]-c[2]; pts.push_back({dx*u[0]+dy*u[1]+dz*u[2],dx*v2[0]+dy*v2[1]+dz*v2[2]});}
    sort(pts.begin(),pts.end(),[](auto&a,auto&b){return atan2(a.second,a.first)<atan2(b.second,b.first);});
    double ar=0; for(size_t i=0;i<pts.size();i++){auto&a=pts[i];auto&bb=pts[(i+1)%pts.size()];ar+=a.first*bb.second-a.second*bb.first;}
    ar=fabs(ar)/2; vol+=ar/(3*nn);
  }
  long cnt=0; int X=(int)ceil(b[0]),Y=(int)ceil(b[1]),Z=(int)ceil(b[2]);
  for(int x=1;x<X;x++)for(int y=1;y<Y;y++)for(int z=1;z<Z;z++){
    bool in=true; for(auto&r:A){if(r[0]*x+r[1]*y+r[2]*z>=1-1e-12){in=false;break;}} if(in)cnt++; }
  double rhs=vol*(1-1/bs[0])*(1-2/bs[1])*(1-3/bs[2]);
  if(rhs<=1e-9) return R;
  R.ok=true;R.ratio=cnt/rhs;R.vol=vol;R.rhs=rhs;R.cnt=cnt;for(int t=0;t<3;t++)R.b[t]=bs[t];return R;
}
int main(int argc,char**argv){
  rng.seed(atoi(argv[1])); int trials=atoi(argv[2]); int maxb=argc>3?atoi(argv[3]):20;
  double best=9;
  for(int tr=0;tr<trials;tr++){
    int k=1+rng()%7; double sc=3+U()*(maxb-3);
    vector<V3> A(k);
    for(auto&r:A)for(auto&t:r){t=U()/sc; if(U()<0.15)t=0;}
    for(int j=0;j<3;j++){A[0][j]=max(A[0][j],0.5/sc);}
    Res cur=eval(A,maxb); if(!cur.ok) continue;
    double step=0.08,T=0.02;
    vector<V3> bestA=A; Res bR=cur;
    for(int it=0;it<20000;it++){
      vector<V3> B=A;
      int i=rng()%k,j=rng()%3;
      double ch=U();
      if(ch<0.7) B[i][j]*=exp(step*N());
      else if(ch<0.8) B[i][j]=0;
      else if(ch<0.9) B[i][j]=U()/sc;
      else {for(auto&r:B)for(auto&t:r)t*=exp(0.01*N());}
      Res r=eval(B,maxb); if(!r.ok) continue;
      if(r.ratio<=cur.ratio || U()<exp(-(r.ratio-cur.ratio)/T)){A=B;cur=r;}
      if(cur.ratio<bR.ratio){bR=cur;bestA=A;}
      T*=0.9997; if(it%4000==3999)step*=0.6;
    }
    if(bR.ratio<best+1e-9){best=min(best,bR.ratio);
      printf("trial %d ratio %.6f cnt %ld vol %.5f rhs %.5f b %.4f %.4f %.4f k=%d\n",tr,bR.ratio,bR.cnt,bR.vol,bR.rhs,bR.b[0],bR.b[1],bR.b[2],k);
      for(auto&r:bestA)printf("  %.6f %.6f %.6f\n",r[0],r[1],r[2]); fflush(stdout);}
  }
}
