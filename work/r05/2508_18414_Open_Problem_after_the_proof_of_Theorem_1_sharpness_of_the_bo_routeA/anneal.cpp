// minimise the number of non-acute triangles of n integer points (exact 128-bit arithmetic, multi-scale moves).
// usage: anneal n seconds seed target ; prints distinct acute hypergraphs (by cheap invariant) attaining the best value
#include <bits/stdc++.h>
using namespace std; typedef __int128 LL; typedef unsigned long long u64;
struct P{long long x,y;}; int n; mt19937_64 R; double U(){return (R()>>11)*0x1p-53;}
inline bool nac(const P&a,const P&b,const P&c){auto d=[](const P&u,const P&v,const P&w){return (LL)(v.x-u.x)*(w.x-u.x)+(LL)(v.y-u.y)*(w.y-u.y)<=0;};return d(a,b,c)||d(b,a,c)||d(c,a,b);}
int cnt(const vector<P>&p,int j,const P&q){int s=0;for(int a=0;a<n;a++)if(a!=j)for(int b=a+1;b<n;b++)if(b!=j)s+=nac(q,p[a],p[b]);return s;}
int main(int c,char**v){n=atoi(v[1]);double secs=atof(v[2]);R.seed(atoi(v[3]));const double B=1e14;
 int best=1e9;map<string,vector<P>>sol;long hits=0,it=0,runs=0;auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<secs){runs++;vector<P>p(n);for(auto&q:p)q={(long long)(B*(2*U()-1)),(long long)(B*(2*U()-1))};
  int E=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++)E+=nac(p[a],p[b],p[d]);
  int IT=20000*n;double T0=0.12*n,T1=0.15;
  for(int i=0;i<IT;i++){it++;double T=T0*pow(T1/T0,(double)i/IT);int j=R()%n;P q=p[j];int w=R()%5;double r=exp(log(B)*(0.15+0.85*U()));
   auto rn=[&](double r){return (long long)(r*(2*U()-1));};
   if(w<=1){q.x+=rn(r);q.y+=rn(r);}
   else if(w==2){int k=R()%n;if(k==j)continue;q={p[k].x+rn(r),p[k].y+rn(r)};}
   else{int k=R()%n,l=R()%n;if(k==l||k==j||l==j)continue;double L=hypot(p[k].x-p[l].x,p[k].y-p[l].y);double e=L*pow(10,-6*U());double dx=p[l].x-p[k].x,dy=p[l].y-p[k].y;
    if(w==3){double s=(2*U()-1)*pow(10,-3*U());if(R()%2)s*=2;q={(long long)(p[k].x-s*dy)+rn(e),(long long)(p[k].y+s*dx)+rn(e)};}
    else{double th=6.283185307*U();q={(long long)((p[k].x+p[l].x)/2.+L/2*cos(th))+rn(e),(long long)((p[k].y+p[l].y)/2.+L/2*sin(th))+rn(e)};}}
   if(llabs(q.x)>4*B||llabs(q.y)>4*B)continue;bool dup=0;for(int k=0;k<n;k++)if(k!=j&&p[k].x==q.x&&p[k].y==q.y)dup=1;if(dup)continue;
   int dE=cnt(p,j,q)-cnt(p,j,p[j]);if(dE<=0||U()<exp(-dE/T)){p[j]=q;E+=dE;}
   if(E<best){best=E;sol.clear();hits=0;}
   if(E==best&&(dE!=0||i==IT-1)){hits++; // invariant: sorted (degree, sorted codegree vector)
     vector<string>rows;for(int a=0;a<n;a++){vector<int>cd;for(int b=0;b<n;b++)if(b!=a){int s=0;for(int d=0;d<n;d++)if(d!=a&&d!=b)s+=nac(p[a],p[b],p[d]);cd.push_back(s);}sort(cd.begin(),cd.end());string z;for(int x:cd)z+=char('0'+x);rows.push_back(z);}
     sort(rows.begin(),rows.end());string k;for(auto&z:rows)k+=z+" ";if(sol.size()<200000&&!sol.count(k))sol[k]=p;}
  }}
 fprintf(stderr,"n=%d best=%d hits=%ld distinct invariants=%zu runs=%ld\n",n,best,hits,sol.size(),runs);
 int o=0;for(auto&s:sol){if(o++>=400)break;printf("%d %d | %s|",n,best,s.first.c_str());for(auto&q:s.second)printf(" %lld %lld",q.x,q.y);puts("");}}
