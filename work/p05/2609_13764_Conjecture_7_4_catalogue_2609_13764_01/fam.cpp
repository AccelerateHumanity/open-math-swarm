// parametrised cover potentials with parity weights: number of bad sigma stuck under single swaps, and #pi having a bad global minimiser
#include <bits/stdc++.h>
using namespace std;int n,m;
bool avoids(const int*s){for(int k=3;k<n;k++){int c=s[k];int H=1e9,Hp=-1,L=-1,Lp=-1;for(int i=k-1;i>=0;i--){int x=s[i];if(x<c){if(L<x){if(L>=0&&Hp>=0&&Lp<Hp)return false;L=x;Lp=i;}}else if(x<H){H=x;Hp=i;}}}return true;}
struct Pt{string nm;function<double(int,int)>f;double w[3];};
int main(int a,char**v){m=atoi(v[1]);n=2*m-1;vector<Pt>Q;
 vector<array<double,3>>Ws={{1,1,1},{2,1.5,1},{4,2,1},{1,1.5,2}};
 for(auto&w:Ws){string ws="w"+to_string(w[0]).substr(0,3)+"/"+to_string(w[1]).substr(0,3)+"/"+to_string(w[2]).substr(0,3);
  for(double al:{0.1,0.25,0.5,0.75,1.0,1.5}){string z=to_string(al).substr(0,4);
   Q.push_back({"area^"+z+" "+ws,[al](int x,int y){return pow(x*y,al);},{w[0],w[1],w[2]}});
   Q.push_back({"min^"+z+" "+ws,[al](int x,int y){return pow(min(x,y),al);},{w[0],w[1],w[2]}});
   Q.push_back({"dx^+dy^"+z+" "+ws,[al](int x,int y){return pow(x,al)+pow(y,al);},{w[0],w[1],w[2]}});
   Q.push_back({"(dx+c)(dy+c),c="+z+" "+ws,[al](int x,int y){return (x+2*al)*(y+2*al);},{w[0],w[1],w[2]}});}
  Q.push_back({"harm "+ws,[](int x,int y){return 1.0*x*y/(x+y);},{w[0],w[1],w[2]}});
  Q.push_back({"xy-1 "+ws,[](int x,int y){return x*y-1.0;},{w[0],w[1],w[2]}});
  Q.push_back({"(x-1)(y-1) "+ws,[](int x,int y){return (x-1.0)*(y-1);},{w[0],w[1],w[2]}});
  Q.push_back({"log(x)log(y)-ish "+ws,[](int x,int y){return (1+log(x))*(1+log(y));},{w[0],w[1],w[2]}});}
 int NQ=Q.size();vector<vector<vector<double>>>tb(NQ,vector<vector<double>>(n+1,vector<double>(n+1)));for(int q=0;q<NQ;q++)for(int x=1;x<n;x++)for(int y=1;y<n;y++)tb[q][x][y]=Q[q].f(x,y);
 int F=1;for(int i=2;i<m;i++)F*=i;vector<vector<int>>R;{vector<int>r(m-1);iota(r.begin(),r.end(),1);do R.push_back(r);while(next_permutation(r.begin(),r.end()));}
 map<vector<int>,int>id;for(int i=0;i<F;i++)id[R[i]]=i;vector<vector<int>>nb(F);for(int i=0;i<F;i++){auto q=R[i];for(int x=0;x<m-1;x++)for(int y=x+1;y<m-1;y++){swap(q[x],q[y]);nb[i].push_back(id[q]);swap(q[x],q[y]);}}
 vector<vector<double>>V(NQ,vector<double>(F));vector<char>ok(F);vector<long>st(NQ),gb(NQ),ab(NQ);vector<int>p(m);iota(p.begin(),p.end(),1);
 do{for(int i=0;i<F;i++){int s[40];for(int k=0;k<m;k++){s[2*k]=2*p[k]-1;if(k<m-1)s[2*k+1]=2*R[i][k];}ok[i]=avoids(s);vector<array<int,3>>E;for(int u=0;u<n;u++){int mn=1e9;for(int w=u+1;w<n;w++)if(s[w]>s[u]&&s[w]<mn){mn=s[w];E.push_back({w-u,mn-s[u],(s[u]%2==0)+(mn%2==0)});}}for(int q=0;q<NQ;q++){double t=0;for(auto&e:E)t+=Q[q].w[e[2]]*tb[q][e[0]][e[1]];V[q][i]=t;}}
  for(int q=0;q<NQ;q++){double b=1e18;for(double x:V[q])b=min(b,x);bool B=0,A=0;for(int i=0;i<F;i++){if(V[q][i]<b+1e-9){if(ok[i])A=1;else B=1;}if(!ok[i]){bool im=0;for(int j:nb[i])if(V[q][j]<V[q][i]-1e-9){im=1;break;}st[q]+=!im;}}gb[q]+=B;ab[q]+=!A;}
 }while(next_permutation(p.begin(),p.end()));
 vector<int>o(NQ);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return make_pair(st[x],gb[x])<make_pair(st[y],gb[y]);});
 printf("m=%d best of %d\n",m,NQ);for(int i=0;i<min(NQ,28);i++){int q=o[i];printf(" %-34s stuck=%ld piBad=%ld allbad=%ld\n",Q[q].nm.c_str(),st[q],gb[q],ab[q]);}}
