// all coefficients of pi_u pibar_b pi_v for a finite Coxeter group given by its Coxeter matrix edges
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**a){int r=atoi(a[1]);vector<vector<double>>B(r,vector<double>(r,0));for(int i=0;i<r;i++)B[i][i]=1;
 for(int i=2;i+2<c;i+=3){int x=atoi(a[i]),y=atoi(a[i+1]),m=atoi(a[i+2]);B[x][y]=B[y][x]=-cos(M_PI/m);}
 typedef vector<double>Vv;auto key=[&](const Vv&p){vector<long>k;for(double z:p)k.push_back(lround(z*1e5));return k;};
 // elements by image of rho-like dominant vector in dual: coordinates h_i=<w.rho,alpha_i>
 // s_i acts: h_j -> h_j - 2B_ij h_i ; length up iff h_i>0  (left multiplication)
 map<vector<long>,int>id;vector<Vv>P;Vv z(r);for(int i=0;i<r;i++)z[i]=1+0.37*i;P.push_back(z);id[key(z)]=0;vector<vector<int>>L;vector<int>len{0},par{-1},ps{-1};
 for(size_t i=0;i<P.size();i++){vector<int>row;for(int s=0;s<r;s++){Vv q=P[i];double h=q[s];for(int j=0;j<r;j++)q[j]-=2*B[s][j]*h;auto k=key(q);auto it=id.find(k);int t;if(it==id.end()){t=P.size();id[k]=t;P.push_back(q);len.push_back(len[i]+1);par.push_back(i);ps.push_back(s);}else t=it->second;row.push_back(t);}L.push_back(row);}
 int N=P.size();printf("order %d\n",N);vector<vector<int>>star(N,vector<int>(N));
 for(int u=0;u<N;u++)for(int x=0;x<N;x++){if(!u)star[u][x]=x;else{int y=star[par[u]][x],s=ps[u];star[u][x]=len[L[y][s]]>len[y]?L[y][s]:y;}}
 map<int,long>H;for(int v=0;v<N;v++){vector<vector<pair<int,int>>>V(N);for(int b=0;b<N;b++){if(!b)V[b]={{v,1}};else{int s=ps[b];for(auto&x:V[par[b]])if(len[L[x.first][s]]>len[x.first]){V[b].push_back(x);V[b].push_back({L[x.first][s],-x.second});}}
  if(V[b].empty())continue;vector<int>R(N);for(int u=0;u<N;u++){for(auto&x:V[b])R[star[u][x.first]]+=x.second;for(auto&x:V[b]){int&y=R[star[u][x.first]];if(y){H[y]++;y=0;}}}}}
 for(auto&k:H)printf(" [%d]=%ld",k.first,k.second);puts("");}
