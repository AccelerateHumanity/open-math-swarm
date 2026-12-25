// Annealing for max f(4 corners + m free points), exact DP, no minimum separation; half the starts are
// near the known equality case (cluster at the centre) or 2-/4-fold symmetric. Usage: ./anneal m restarts iters seed
#include <bits/stdc++.h>
using namespace std; static float dp[1<<14][16];
typedef vector<array<double,2>> P;
double f(const P&x){int n=x.size(),N=1<<n;float D[16][16];
 for(int i=0;i<n;i++)for(int j=0;j<16;j++)D[i][j]=(j<n&&j!=i)?pow(x[i][0]-x[j][0],2)+pow(x[i][1]-x[j][1],2):1e9;
 for(int s=1;s<N;s++){if(!(s&(s-1))){for(int j=0;j<16;j++)dp[s][j]=1e9;dp[s][__builtin_ctz(s)]=0;continue;}
  for(int j=0;j<16;j++){if(j>=n||!(s>>j&1)){dp[s][j]=1e9;continue;}float*a=dp[s^(1<<j)],b=1e9;
   for(int i=0;i<16;i++){float c=a[i]+D[j][i];b=c<b?c:b;}dp[s][j]=b;}}
 return *min_element(dp[N-1],dp[N-1]+16);}
int main(int c,char**v){int m=atoi(v[1]),R=atoi(v[2]),I=atoi(v[3]);mt19937 r(atoi(v[4]));uniform_real_distribution<double>U(0,1);normal_distribution<double>G;
 auto cl=[](double t){return min(1.,max(0.,t));};double B=0;P bx;
 for(int t=0;t<R;t++){P x={{0,0},{1,0},{1,1},{0,1}};int mode=t%4;double s0=mode==1?0.1:0.3;
  for(int i=0;i<m;i++){if(mode==1&&i<2+(int)(r()%m))x.push_back({cl(.5+.05*G(r)),cl(.5+.05*G(r))});
   else if(mode==2&&i%2)x.push_back({1-x.back()[0],1-x.back()[1]});
   else if(mode==3&&i%4){auto p=x.back();x.push_back({1-p[1],p[0]});}
   else x.push_back({U(r),U(r)});}
  double cur=f(x);for(int k=0;k<I;k++){double q=1-k/(double)I,T=.03*q*q,s=s0*q*q+1e-3;P y=x;int i=4+r()%m;
   for(int d=0;d<2;d++)y[i][d]=cl(y[i][d]+s*G(r));double z=f(y);if(z>=cur||U(r)<exp((z-cur)/(T+1e-9)))cur=z,x=y;if(cur>B)B=cur,bx=x;}}
 printf("m=%d best=%.5f",m,B);for(auto&p:bx)printf(" (%.3f,%.3f)",p[0],p[1]);puts("");}
