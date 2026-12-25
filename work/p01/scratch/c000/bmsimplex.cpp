// Upper estimate (local search) of d_BM(C, simplex) for polytopes C in R^N, and outer random search maximising it.
// rat(T) = 1 + sum_i max_{v in V}(-lambda_i(v)), T subset C.   mode 1: centroid version 1+(N+1) max_i max_v(-lambda_i(v))
#include <bits/stdc++.h>
using namespace std;
#ifndef N
#define N 3
#endif
typedef array<double,N> P; typedef vector<P> VP;
mt19937_64 rg; double U(){return uniform_real_distribution<double>(0,1)(rg);} double G(){static normal_distribution<double> d;return d(rg);}
int mode=0;
struct F{P a;};
// facets via brute force, origin assumed interior (we recentre at the mean): a.x<=1
vector<F> facets(const VP&V){vector<F> R;int m=V.size();vector<int> id(N);
 function<void(int,int)> rec=[&](int k,int s){ if(k==N){double M[N][N+1];for(int i=0;i<N;i++){for(int j=0;j<N;j++)M[i][j]=V[id[i]][j];M[i][N]=1;}
  for(int c=0;c<N;c++){int p=c;for(int r=c+1;r<N;r++)if(fabs(M[r][c])>fabs(M[p][c]))p=r;if(fabs(M[p][c])<1e-10)return;swap(M[p],M[c]);
   for(int r=0;r<N;r++)if(r!=c){double f=M[r][c]/M[c][c];for(int j=c;j<=N;j++)M[r][j]-=f*M[c][j];}}
  F f;for(int i=0;i<N;i++)f.a[i]=M[i][N]/M[i][i];
  for(auto&v:V){double s=0;for(int j=0;j<N;j++)s+=f.a[j]*v[j];if(s>1+1e-9)return;}R.push_back(f);return;}
  for(int i=s;i<m;i++){id[k]=i;rec(k+1,i+1);}};
 rec(0,0);return R;}
double rat(const array<P,N+1>&T,const VP&V){double M[N+1][2*(N+1)];
 for(int j=0;j<=N;j++){for(int i=0;i<N;i++)M[i][j]=T[j][i];M[N][j]=1;for(int i=0;i<=N;i++)M[i][N+1+j]=i==j;}
 for(int c=0;c<=N;c++){int p=c;for(int r=c+1;r<=N;r++)if(fabs(M[r][c])>fabs(M[p][c]))p=r;if(fabs(M[p][c])<1e-9)return 1e9;swap(M[p],M[c]);double q=1/M[c][c];for(int j=0;j<2*N+2;j++)M[c][j]*=q;
  for(int r=0;r<=N;r++)if(r!=c){double f=M[r][c];if(f)for(int j=0;j<2*N+2;j++)M[r][j]-=f*M[c][j];}}
 double S=1,mx=0;for(int i=0;i<=N;i++){double m=-1e9;for(auto&v:V){double l=M[i][N+1+N];for(int k=0;k<N;k++)l+=M[i][N+1+k]*v[k];m=max(m,-l);}S+=m;mx=max(mx,m);}
 return mode?1+(N+1)*mx:S;}
void clip(P&x,const vector<F>&f){double g=1;for(auto&h:f){double s=0;for(int j=0;j<N;j++)s+=h.a[j]*x[j];g=max(g,s);}for(auto&c:x)c/=g;}
double dist(VP V,int starts,int iters,array<P,N+1>*best=0){P c{};for(auto&v:V)for(int j=0;j<N;j++)c[j]+=v[j]/V.size();for(auto&v:V)for(int j=0;j<N;j++)v[j]-=c[j];
 auto f=facets(V);if(f.empty())return 0;double B=1e9;
 for(int s=0;s<starts;s++){array<P,N+1>T;double b=1e9;for(int t=0;t<30;t++){array<P,N+1>Q;for(auto&x:Q){x=V[rg()%V.size()];if(U()<.5){double w=U();auto&y=V[rg()%V.size()];for(int j=0;j<N;j++)x[j]=w*x[j]+(1-w)*y[j];}}double r=rat(Q,V);if(r<b){b=r;T=Q;}}
  if(b>1e8)continue;double h=.3;for(int it=0;it<iters&&h>1e-7;it++){auto Q=T;int w=U()<.4?rg()%(N+1):-1;for(int i=0;i<=N;i++)if(w<0||w==i){for(auto&z:Q[i])z+=h*G();clip(Q[i],f);}double r=rat(Q,V);if(r<b){b=r;T=Q;h*=1.6;}else h*=.97;}
  if(b<B){B=b;if(best)*best=T;}}
 return B;}
int main(int c,char**v){int m=atoi(v[1]);rg.seed(atoi(v[2]));double tl=atof(v[3]);mode=c>4?atoi(v[4]):0;
 #ifdef CLIMB
 {VP V(m);for(auto&p:V)for(auto&z:p)cin>>z;auto t1=time(0);double cur=dist(V,300,3000),h=.15;printf("start %.6f\n",cur);
  while(time(0)-t1<tl&&h>1e-4){VP W=V;if(U()<.5){auto&p=W[rg()%m];for(auto&z:p)z+=h*G();}else for(auto&p:W)for(auto&z:p)z+=h*G()*.5;
   double d=dist(W,8,500);if(d>cur)d=min(d,dist(W,60,1500));if(d>cur)d=min(d,dist(W,200,2500));if(d>cur){cur=d;V=W;h*=1.4;}else h*=.97;}
  printf("end %.6f (recheck %.6f):",cur,dist(V,1500,6000));for(auto&p:V){printf(" (");for(auto z:p)printf("%.4f ",z);printf(")");}puts("");return 0;}
 #endif
 #ifdef STDINV
 VP V(m);for(auto&p:V)for(auto&z:p)cin>>z;printf("%.6f\n",dist(V,400,4000));return 0;
 #endif
 auto t0=time(0);double all=0;VP AV;
 while(time(0)-t0<tl){VP V(m);for(auto&p:V){double r=0;for(auto&z:p){z=G();r+=z*z;}for(auto&z:p)z/=sqrt(r);}double cur=dist(V,15,600),h=.3;int fail=0;
  while(time(0)-t0<tl&&h>2e-4){VP W=V;if(U()<.5){auto&p=W[rg()%m];for(auto&z:p)z+=h*G();}else for(auto&p:W)for(auto&z:p)z+=h*G()*.5;
   double d=dist(W,6,400);if(d>cur)d=min(d,dist(W,40,1200));if(d>cur){cur=d;V=W;h*=1.5;}else h*=.95;}
  cur=dist(V,300,4000);if(cur>all){all=cur;AV=V;printf("%d pts best %.6f:",m,all);for(auto&p:V){printf(" (");for(auto z:p)printf("%.4f ",z);printf(")");}puts("");fflush(stdout);}}
}
