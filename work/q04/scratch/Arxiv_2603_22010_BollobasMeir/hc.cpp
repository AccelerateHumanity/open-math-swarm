// random hill-climb maximizing optimal tour cost; k n secs seed
#include <bits/stdc++.h>
using namespace std; typedef double D; int k,n; mt19937_64 g;
D U(){return uniform_real_distribution<D>(0,1)(g);}
static D dp[1<<12][12];
D cost(const vector<vector<D>>&x){ static D d[13][13];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){D s=0;for(int c=0;c<k;c++)s+=(x[i][c]-x[j][c])*(x[i][c]-x[j][c]);d[i][j]=pow(s,k/2.0);}
 if(n==2)return 2*d[0][1]; int m=n-1,F=(1<<m)-1;
 for(int S=1;S<=F;S++)for(int j=0;j<m;j++)if(S>>j&1){int R=S^(1<<j); if(!R){dp[S][j]=d[m][j];continue;} D b=1e99; for(int i=0;i<m;i++)if(R>>i&1)b=min(b,dp[R][i]+d[i][j]); dp[S][j]=b;}
 D b=1e99; for(int j=0;j<m;j++)b=min(b,dp[F][j]+d[j][m]); return b;}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);D T=atof(v[3]);g.seed(atoi(v[4]));
 D bd=k==3?pow(2,3.5):2*pow(k,k/2.0); D best=0;vector<vector<D>>bx;auto t0=clock();int st=0;
 auto el=[&]{return D(clock()-t0)/CLOCKS_PER_SEC;};
 while(el()<T){st++;vector<vector<D>>x(n,vector<D>(k));int mode=g()%3;for(auto&p:x)for(auto&a:p)a=mode==0?U():mode==1?D(g()%2):D(g()%3)/2;
  D cu=cost(x);int fail=0;D s=.5,temp=0.05*bd; int lim=n>=9?1500:4000;
  for(int it=0;it<8*lim&&fail<lim&&el()<T;it++){auto y=x;int i=g()%n,r=g()%5;D z=s*pow(10,-3*U());
   if(r==0)y[i][g()%k]=D(g()%2);else if(r==1){for(auto&a:y[i])a=min(1.,max(0.,a+z*(2*U()-1)));}
   else if(r==2){int q=g()%k;y[i][q]=min(1.,max(0.,y[i][q]+z*(2*U()-1)));}
   else if(r==3){for(auto&p:y)for(auto&a:p)a=min(1.,max(0.,a+.2*z*(2*U()-1)));}
   else {y[i][g()%k]=D(g()%2);y[g()%n][g()%k]=D(g()%2);}
   D q=cost(y);if(q>cu+1e-12){fail=0;x=y;cu=q;}else{fail++;if(q>=cu||U()<exp((q-cu)/temp))x=y,cu=q;}temp*=.998;
   if(cu>best){best=cu;bx=x;}}}
 printf("k=%d n=%d ratio=%.6f starts=%d :",k,n,best/bd,st);if(n<=9)for(auto&p:bx){printf(" (");for(auto a:p)printf("%.2f ",a);printf(")");}puts("");}
