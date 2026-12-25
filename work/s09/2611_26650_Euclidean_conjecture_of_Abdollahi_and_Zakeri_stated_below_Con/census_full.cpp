// As enum.cpp, but the neighbourhood of the new vertex is found by depth-first search with hereditary pruning.
#include <bits/stdc++.h>
#include <eigen3/Eigen/Dense>
extern "C" {
#include <nauty/nauty.h>
}
using namespace std; const int MX=26; typedef array<uint32_t,MX> Gr;
const double C=10-4*sqrt(5.0)+1e-9;
static optionblk opt;
string ntog6(graph*c,int,int n){string s(1,char(63+n));int b=0,v=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){v=v*2+((c[i]&bit[j])?1:0);if(++b==6){s+=char(63+v);b=v=0;}}if(b)s+=char(63+(v<<(6-b)));return s+"\n";}
typedef Eigen::Matrix<double,Eigen::Dynamic,Eigen::Dynamic,0,MX,MX> Mat;
Gr canon(const Gr&g,int n,string*s=0){ graph a[MX],c[MX];int lab[MX],ptn[MX],orb[MX];statsblk st;
 for(int i=0;i<n;i++){a[i]=0;for(int j=0;j<n;j++)if(g[i]>>j&1)a[i]|=bit[j];}
 densenauty(a,lab,ptn,orb,&opt,&st,1,n,c);if(s)*s=ntog6(c,1,n);Gr r{};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(c[i]&bit[j])r[i]|=1u<<j;return r;}
double phi(const Mat&M,int k,Mat*ev=0){Eigen::SelfAdjointEigenSolver<Mat>e(M.topLeftCorner(k,k),Eigen::EigenvaluesOnly);auto&x=e.eigenvalues();
 double p=0;for(int i=0;i<k;i++){if(i<k-1&&x(i)>1)p+=(x(i)-1)*(x(i)-1);if(x(i)<-1)p+=(x(i)+1)*(x(i)+1);}if(ev)*ev=x;return p;}
int main(int ac,char**av){int Q=atoi(av[1]);DEFAULTOPTIONS_GRAPH(o);opt=o;opt.getcanon=TRUE;
 std::set<Gr> L;Gr z{};L.insert(z);
 for(int n=1;n<Q;n++){std::set<Gr>R; vector<pair<double,string>> best; int N=n+1;
  for(auto&g:L){ Mat M(N,N); // new vertex index 0, old i -> i+1
   M(0,0)=1;for(int i=0;i<n;i++)for(int j=0;j<n;j++)M(i+1,j+1)=1-(int)(g[i]>>j&1);
   function<void(int,uint32_t)> rec=[&](int k,uint32_t s){
    if(k==n){Mat ev;if(phi(M,N,&ev)>C)return;Gr h=g;h[n]=s;for(int j=0;j<n;j++)if(s>>j&1)h[j]|=1u<<n;string str;
     if(!R.insert(canon(h,N,&str)).second)return;
     if(N%2==0){double t=0;for(int i=0;i<N;i++){double tg=i==N-1?N-1:(i>=N/2-1?1:-1);t+=(ev(i)-tg)*(ev(i)-tg);}best.push_back({t,str});}
     return;}
    for(int b=0;b<2;b++){M(0,k+1)=M(k+1,0)=1-b;if(k>=2&&k<n-1&&phi(M,k+2)>C)continue;rec(k+1,s|((uint32_t)b<<k));}
   };rec(0,0);}
  L.swap(R);sort(best.begin(),best.end());printf("order %d: %zu ;",N,L.size());for(size_t i=0;i<min<size_t>(5,best.size());i++){best[i].second.pop_back();printf(" %.5f %s",best[i].first,best[i].second.c_str());}puts("");fflush(stdout);
  ofstream f("/root/lab/tmp/b/P"+to_string(N)+".g6");for(auto&g:L){graph c[MX];for(int i=0;i<N;i++){c[i]=0;for(int j=0;j<N;j++)if(g[i]>>j&1)c[i]|=bit[j];}f<<ntog6(c,1,N);}
 }
}
