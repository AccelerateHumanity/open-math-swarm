// Local search for max over X (4 corners + m free points in the unit square) of
//  f(X) = min Hamiltonian path cost (squared distances)
//  g(X) = same with endpoints restricted to be two adjacent corners
#include <bits/stdc++.h>
using namespace std; typedef vector<array<double,2>> P;
double D[16][16]; static double dp[1<<14][14];
void solve(const P&x,double&f,double&g){int n=x.size(),N=1<<n;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=pow(x[i][0]-x[j][0],2)+pow(x[i][1]-x[j][1],2);
 auto run=[&](int st){for(int s=0;s<N;s++)for(int i=0;i<n;i++)dp[s][i]=1e9;
  for(int i=0;i<n;i++)if(st<0||st==i)dp[1<<i][i]=0;
  for(int s=1;s<N;s++)for(int i=0;i<n;i++)if(dp[s][i]<1e8)for(int j=0;j<n;j++)if(!(s>>j&1)){double c=dp[s][i]+D[i][j];double&r=dp[s|1<<j][j];if(c<r)r=c;}};
 run(-1);f=1e9;for(int i=0;i<n;i++)f=min(f,dp[N-1][i]);
 g=1e9;run(0);g=min(dp[N-1][1],dp[N-1][3]);run(2);g=min(g,min(dp[N-1][1],dp[N-1][3]));}
int main(int c,char**v){int m=atoi(v[1]);int which=atoi(v[2]);int restarts=atoi(v[3]);mt19937 r(atoi(v[4]));uniform_real_distribution<double>U(0,1);normal_distribution<double>G;
 double best=0;P bx;for(int t=0;t<restarts;t++){P x={{0,0},{1,0},{1,1},{0,1}};
  for(int i=0;i<m;i++)x.push_back({U(r),U(r)});double f,g;solve(x,f,g);double cur=which?g:f;
  int it=1500;for(int k=0;k<it;k++){double T=0.05*pow(1-k/(double)it,2),s=0.3*pow(1-k/(double)it,2)+1e-3;P y=x;int i=4+r()%m;for(int q=0;q<2;q++)y[i][q]=min(1.,max(0.,y[i][q]+s*G(r)));
   // keep free points distinct from corners/other points by 0.1 to exclude degenerate limits
   bool ok=true;for(int j=0;j<(int)y.size();j++)if(j!=i&&hypot(y[i][0]-y[j][0],y[i][1]-y[j][1])<0.1)ok=false;
   if(!ok)continue;solve(y,f,g);double z=which?g:f;if(z>cur||U(r)<exp((z-cur)/(T+1e-9))){cur=z;x=y;}
   if(cur>best){best=cur;bx=x;}}}
 printf("m=%d which=%d best=%.6f :",m,which,best);for(auto&p:bx)printf(" (%.3f,%.3f)",p[0],p[1]);puts("");}
