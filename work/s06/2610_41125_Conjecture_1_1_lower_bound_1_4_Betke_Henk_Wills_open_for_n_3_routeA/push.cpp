// Route A: local search over anti-blocking polytopes B = {x>=0 : a_k.x <= 1} in R^3,
// with "push" step: each facet moved outward until it touches a lattice point that would
// otherwise become interior. Ratio = #(int B cap Z^3_{>0}) / (vol (1-1/b1)(1-2/b2)(1-3/b3)).
#include <bits/stdc++.h>
using namespace std;
typedef array<double,3> V3;
int G = 60;
mt19937_64 rng;
double U(){ return uniform_real_distribution<double>(0,1)(rng); }
double N01(){ return normal_distribution<double>(0,1)(rng); }
typedef vector<V3> Mat;
const double EPS=1e-11;
double dot(const V3&a,const V3&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
V3 cross(const V3&a,const V3&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
V3 sub(const V3&a,const V3&b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
V3 intercepts(const Mat&A){ V3 b; for(int j=0;j<3;j++){double m=0; for(auto&a:A) m=max(m,a[j]); b[j]= m>0?1/m:1e18;} return b;}
// volume via vertex enumeration
double volume(const Mat&A){
  int k=A.size(); vector<V3> n; vector<double> c;
  for(auto&a:A){n.push_back(a);c.push_back(1);}
  for(int j=0;j<3;j++){V3 e={0,0,0}; e[j]=-1; n.push_back(e); c.push_back(0);}
  int m=n.size(); vector<V3> verts;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++){
    V3 a=n[i],b=n[j],d=n[l]; double det=dot(a,cross(b,d)); if(fabs(det)<1e-14) continue;
    V3 x; V3 r={c[i],c[j],c[l]};
    // Cramer
    V3 bc=cross(b,d), da=cross(d,a), ab=cross(a,b);
    for(int t=0;t<3;t++) x[t]=(r[0]*bc[t]+r[1]*da[t]+r[2]*ab[t])/det;
    bool ok=true; for(int q=0;q<m;q++) if(dot(n[q],x)>c[q]+1e-9){ok=false;break;}
    if(ok) verts.push_back(x);
  }
  double vol=0;
  for(int f=0;f<k;f++){
    vector<V3> P; for(auto&v:verts) if(fabs(dot(n[f],v)-1)<1e-9) P.push_back(v);
    if(P.size()<3) continue;
    // dedupe
    vector<V3> Q; for(auto&p:P){bool dup=false; for(auto&q:Q) if(fabs(p[0]-q[0])+fabs(p[1]-q[1])+fabs(p[2]-q[2])<1e-9) dup=true; if(!dup) Q.push_back(p);}
    if(Q.size()<3) continue;
    V3 cen={0,0,0}; for(auto&q:Q) for(int t=0;t<3;t++) cen[t]+=q[t]/Q.size();
    V3 nn=n[f]; double nl=sqrt(dot(nn,nn)); for(int t=0;t<3;t++) nn[t]/=nl;
    V3 u=sub(Q[0],cen); double ul=sqrt(dot(u,u)); for(int t=0;t<3;t++) u[t]/=ul; V3 w=cross(nn,u);
    sort(Q.begin(),Q.end(),[&](const V3&p,const V3&q){V3 pp=sub(p,cen),qq=sub(q,cen); return atan2(dot(pp,w),dot(pp,u))<atan2(dot(qq,w),dot(qq,u));});
    V3 s={0,0,0}; for(size_t i=0;i<Q.size();i++){V3 cr=cross(Q[i],Q[(i+1)%Q.size()]); for(int t=0;t<3;t++) s[t]+=cr[t];}
    double area=fabs(dot(s,nn))/2; vol+=area*(1/nl)/3;
  }
  return vol;
}
bool inside(const Mat&A,int x,int y,int z,int skip=-1){ for(int i=0;i<(int)A.size();i++){ if(i==skip) continue; if(A[i][0]*x+A[i][1]*y+A[i][2]*z>=1-EPS) return false;} return true; }
long long countInt(const Mat&A){ long long c=0; for(int x=1;x<G;x++){ if(!inside(A,x,1,1)) break; for(int y=1;y<G;y++){ if(!inside(A,x,y,1)) break; for(int z=1;z<G;z++){ if(!inside(A,x,y,z)) break; c++; }}} return c; }
void push(Mat&A){
  vector<int> ord(A.size()); iota(ord.begin(),ord.end(),0); shuffle(ord.begin(),ord.end(),rng);
  for(int k:ord){
    double s=1e18;
    for(int x=1;x<G;x++){ if(!inside(A,x,1,1,k)) break; for(int y=1;y<G;y++){ if(!inside(A,x,y,1,k)) break; for(int z=1;z<G;z++){ if(!inside(A,x,y,z,k)) break; double v=A[k][0]*x+A[k][1]*y+A[k][2]*z; if(v>=1-EPS) {s=min(s,v);} }}}
    if(s<1e17 && s>1) for(int t=0;t<3;t++) A[k][t]/=s;
  }
}
struct Res{double ratio; long long cnt; double vol; V3 b;};
bool eval(const Mat&A, Res&r){
  V3 b=intercepts(A); V3 bs=b; sort(bs.begin(),bs.end(),greater<double>());
  if(bs[0]>G-3) return false; if(bs[2]<3) return false;
  r.vol=volume(A); r.cnt=countInt(A); r.b=bs;
  double rhs=r.vol*(1-1/bs[0])*(1-2/bs[1])*(1-3/bs[2]); if(rhs<1e-9) return false;
  r.ratio=r.cnt/rhs; return true;
}
int main(int argc,char**argv){
  int seed=atoi(argv[1]); int NT=atoi(argv[2]); int ITS=argc>3?atoi(argv[3]):2000; double maxs=argc>4?atof(argv[4]):12;
  rng.seed(seed);
  double best=9;
  for(int tr=0;tr<NT;tr++){
    int k=1+rng()%6; double sc=3.05+U()*(maxs-3); double pw=0.3+U()*3;
    Mat A(k); for(int i=0;i<k;i++) for(int t=0;t<3;t++) A[i][t]=pow(U(),pw)/sc;
    for(int t=0;t<3;t++) A[0][t]=(0.2+0.8*U())/sc;
    push(A); Res r; if(!eval(A,r)) continue; double cur=r.ratio; double step=0.15;
    for(int it=0;it<ITS;it++){
      Mat B=A; int mode=rng()%4;
      if(mode==0){ for(auto&a:B) for(int t=0;t<3;t++) a[t]*=exp(step*N01()); }
      else if(mode==1){ int i=rng()%B.size(); for(int t=0;t<3;t++) B[i][t]*=exp(step*N01()); if(U()<0.2) B[i][rng()%3]=0; }
      else if(mode==2 && B.size()<9){ V3 a; double mx=0; for(auto&q:B) for(int t=0;t<3;t++) mx=max(mx,q[t]); for(int t=0;t<3;t++) a[t]=U()*mx*(U()<0.3?0:1); if(a[0]+a[1]+a[2]==0) continue; B.push_back(a);}
      else if(B.size()>1){ B.erase(B.begin()+rng()%B.size()); }
      bool okb=true; for(int t=0;t<3;t++){double m=0; for(auto&q:B) m=max(m,q[t]); if(m<=0) okb=false;} if(!okb) continue;
      push(B); Res rr; if(!eval(B,rr)) continue;
      if(rr.ratio<=cur){A=B;cur=rr.ratio;r=rr;}
      if(it%(ITS/5+1)==ITS/5) step*=0.5;
    }
    if(cur<best || cur<1.0001){ best=min(best,cur);
      printf("trial %d ratio %.6f cnt %lld vol %.6f b %.5f %.5f %.5f\n",tr,cur,r.cnt,r.vol,r.b[0],r.b[1],r.b[2]);
      for(auto&a:A) printf("  %.12g %.12g %.12g\n",a[0],a[1],a[2]); fflush(stdout);
    }
  }
}
