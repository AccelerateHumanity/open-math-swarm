// Products of Phi_n, n composite, with at most K distinct indices, degree in [lo,hi], unimodal / log-concave?
#include <bits/stdc++.h>
using namespace std; typedef vector<long long> V;
V mul(const V&a,const V&b){V r(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];return r;}
V dv(V a,const V&b){V q(a.size()-b.size()+1);for(int i=q.size()-1;i>=0;i--){q[i]=a[i+b.size()-1];for(size_t j=0;j<b.size();j++)a[i+j]-=q[i]*b[j];}return q;}
map<int,V> P; V phi(int n){if(P.count(n))return P[n];V p(n+1,0);p[0]=-1;p[n]=1;for(int d=1;d<n;d++)if(n%d==0)p=dv(p,phi(d));return P[n]=p;}
vector<int> N; int H,K; long long cnt=0; map<int,int> found;
bool uni(const V&f){int m=(f.size()-1)/2;for(int i=0;i<m;i++)if(f[i]>f[i+1])return 0;return 1;}
bool lc(const V&f){for(size_t i=1;i+1<f.size();i++)if((__int128)f[i]*f[i]<(__int128)f[i-1]*f[i+1])return 0;return 1;}
vector<pair<int,int>> st;
void rec(size_t s,const V&f,int k){
 if(k==0)return;
 for(size_t i=s;i<N.size();i++){const V&p=P[N[i]];V g=f;int e=0;
  while((int)(g.size()+p.size()-2)<=H){g=mul(g,p);e++;st.push_back({N[i],e});cnt++;
   if(g[0]==1&&uni(g)){int d=g.size()-1;if(found[d]++<4){printf("deg %d%s:",d,lc(g)?" LC":"");for(auto&x:st)printf(" %d^%d",x.first,x.second);puts("");fflush(stdout);}}
   rec(i+1,g,k-1);st.pop_back();}}}
int main(int c,char**v){H=atoi(v[1]);K=atoi(v[2]);int M=atoi(v[3]);
 for(int n=4;n<=M;n++){bool pr=1;for(int d=2;d*d<=n;d++)if(n%d==0)pr=0;if(!pr&&(int)phi(n).size()-1<=H)N.push_back(n);}
 rec(0,V{1},K);printf("checked %lld\n",cnt);for(auto&x:found)printf("%d:%d ",x.first,x.second);puts("");}
