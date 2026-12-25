// N(B_R): number of convex lattice polygons in the disc of radius R, by adding primitive edges in angular order.
#include <bits/stdc++.h>
using namespace std; typedef long double D;
int main(int c,char**a){ const double K=6*M_PI*cbrt(1.2020569031595942/(4*M_PI*M_PI/6));
 printf("constant c* = %.6f\n",K);
 for(int q=1;q<c;q++){int R=atoi(a[q]);int L=2*R+1,S=3*L; // padding
  auto id=[&](int x,int y){return (y+R+L)*S+(x+R+L);};
  vector<pair<int,int>>dir; for(int x=-2*R;x<=2*R;x++)for(int y=-2*R;y<=2*R;y++)if((x||y)&&__gcd(abs(x),abs(y))==1&&x*x+y*y<=4*R*R)dir.push_back({x,y});
  auto h=[](pair<int,int>p){return (p.second<0||(p.second==0&&p.first<0))?1:0;};
  sort(dir.begin(),dir.end(),[&](auto u,auto v){if(h(u)!=h(v))return h(u)<h(v);return u.first*v.second-u.second*v.first>0;});
  vector<pair<int,int>>P; for(int y=-R;y<=R;y++)for(int x=-R;x<=R;x++)if(x*x+y*y<=R*R)P.push_back({x,y});
  D N=0; vector<D>f(S*S);
  for(auto s:P){fill(f.begin(),f.end(),0);f[id(s.first,s.second)]=1;
   for(auto v:dir){int off=v.second*S+v.first;
    if(v.second>0||(v.second==0&&v.first>0)){for(auto&p:P){int i=id(p.first,p.second);f[i]+=f[i-off];}}
    else for(int j=P.size()-1;j>=0;j--){int i=id(P[j].first,P[j].second);f[i]+=f[i-off];}}
   N+=f[id(s.first,s.second)]-1;}
  D W=P.size();N-=W*(W-1)/2;
  printf("R=%d N=%.0Lf logN=%.4Lf logN/R^(2/3)=%.4Lf\n",R,N,logl(N),logl(N)/powl(R,2.0L/3));fflush(stdout);}
}
