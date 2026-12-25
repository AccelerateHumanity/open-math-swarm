// Censuses of graphs G with Phi(J-A(G)) <= c = 10-4 sqrt 5 (hereditary), by one-vertex extension.
// Usage: census full Q | census chain Q | census deg8 Q
//  full : all graphs of the class of order <= Q
//  chain: only e(F) <= (1/2+eta)|F| and the new vertex has maximum degree in the new graph
//  deg8 : only maximum degree <= 8; at order Q also all one-vertex extensions of order-(Q-1) members, new degree >= Q-4
// Output files: OUT/<mode>_<order>.g6 ; for even orders the smallest values of s2 are printed.
#include <bits/stdc++.h>
#include <eigen3/Eigen/Dense>
extern "C" {
#include <nauty/nauty.h>
}
using namespace std; typedef uint64_t u64; const int MX=62; typedef vector<u64> Gr;
const double C=10-4*sqrt(5.0), TOL=1e-9, ETA=sqrt(C);
static optionblk opt; typedef Eigen::MatrixXd Mat; typedef Eigen::VectorXd Vec;
Gr canon(const Gr&g){int n=g.size();graph a[MX],c[MX];int lab[MX],ptn[MX],orb[MX];statsblk st;
 for(int i=0;i<n;i++){a[i]=0;for(int j=0;j<n;j++)if(g[i]>>j&1)a[i]|=bit[j];}
 densenauty(a,lab,ptn,orb,&opt,&st,1,n,c);Gr r(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(c[i]&bit[j])r[i]|=1ull<<j;return r;}
string g6(const Gr&g){int n=g.size();string s(1,char(63+n));int b=0,v=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){v=v*2+(int)(g[i]>>j&1);if(++b==6){s+=char(63+v);b=v=0;}}if(b)s+=char(63+(v<<(6-b)));return s;}
double phi(const Mat&M,int k,Vec*ev=0){Eigen::SelfAdjointEigenSolver<Mat>e(M.topLeftCorner(k,k),Eigen::EigenvaluesOnly);if(e.info()!=Eigen::Success)abort();const Vec&x=e.eigenvalues();
 double p=0;for(int i=0;i<k;i++){if(i<k-1&&x(i)>1)p+=(x(i)-1)*(x(i)-1);if(x(i)<-1)p+=(x(i)+1)*(x(i)+1);}if(ev)*ev=x;return p;}
double s2(const Vec&x){int N=x.size();double t=0;for(int i=0;i<N;i++){double tg=i==N-1?N-1:(i>=N/2-1?1:-1);t+=(x(i)-tg)*(x(i)-tg);}return t;}
int main(int ac,char**av){string mode=av[1];int Q=atoi(av[2]);string out=av[3];DEFAULTOPTIONS_GRAPH(o);opt=o;opt.getcanon=TRUE;
 bool chain=mode=="chain",deg8=mode=="deg8";
 std::set<Gr> L;L.insert(Gr(1,0));
 auto extend=[&](const Gr&g,int lo,int hi,bool newmax,function<void(const Gr&,const Vec&)> f){int n=g.size(),N=n+1;Mat M(N,N);M(0,0)=1;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)M(i+1,j+1)=1-(int)(g[i]>>j&1);
  vector<int> dg(n);for(int i=0;i<n;i++)dg[i]=__builtin_popcountll(g[i]);
  function<void(int,u64,int)> rec=[&](int k,u64 s,int d){if(d>hi||d+n-k<lo)return;
   if(k==n){if(newmax)for(int j=0;j<n;j++)if(dg[j]+(int)(s>>j&1)>d)return;
    Vec ev;if(phi(M,N,&ev)>C+TOL)return;Gr h=g;h.push_back(s);for(int j=0;j<n;j++)if(s>>j&1)h[j]|=1ull<<n;f(h,ev);return;}
   for(int b=0;b<2;b++){M(0,k+1)=M(k+1,0)=1-b;if(k>=2&&k<n-1&&phi(M,k+2)>C+TOL)continue;rec(k+1,s|((u64)b<<k),d+b);}
  };rec(0,0,0);};
 for(int n=1;n<Q;n++){int N=n+1;std::set<Gr>R;vector<pair<double,string>>best;
  auto add=[&](const Gr&h,const Vec&ev){int e=0;for(auto x:h){int d=__builtin_popcountll(x);e+=d;if(deg8&&d>8)return;}e/=2;if(chain&&e>(0.5+ETA)*N+TOL)return;
   Gr c=canon(h);if(!R.insert(c).second)return;if(N%2==0)best.push_back({s2(ev),g6(c)});};
  for(auto&g:L){int e=0;for(auto x:g)e+=__builtin_popcountll(x);e/=2;int hi=n;if(chain)hi=min(n,(int)floor((0.5+ETA)*N+TOL)-e);if(deg8)hi=min(n,8);if(hi<0)continue;extend(g,0,hi,chain,add);}
  if(deg8&&N==Q){std::set<Gr>H;for(auto&g:L)extend(g,Q-4,Q,false,[&](const Gr&h,const Vec&){H.insert(canon(h));});ofstream f(out+"/hub_"+to_string(N)+".g6");for(auto&g:H)f<<g6(g)<<"\n";printf("hub graphs of order %d: %zu\n",N,H.size());}
  L.swap(R);sort(best.begin(),best.end());int cnt=0;for(auto&b:best)cnt+=b.first<=C+TOL;
  printf("order %d: %zu graphs",N,L.size());if(N%2==0){printf("; s2<=c: %d; smallest:",cnt);for(size_t i=0;i<min<size_t>(4,best.size());i++)printf(" %.6f %s",best[i].first,best[i].second.c_str());}puts("");fflush(stdout);
  ofstream f(out+"/"+mode+"_"+to_string(N)+".g6");for(auto&g:L)f<<g6(g)<<"\n";}
}
