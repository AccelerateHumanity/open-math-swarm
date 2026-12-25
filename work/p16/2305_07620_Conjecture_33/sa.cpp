// annealing: minimise degree of prod Phi_n^e with nonneg coeffs and W_t(e)<0, W_t = sum e_n sum_{a|n} mu(n/a) min(a,t)
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V;
int mu(int n){int r=1;for(int p=2;n>1;p++)if(n%p==0){n/=p;if(n%p==0)return 0;r=-r;}return r;}
map<int,V> C; V dv(V p,const V&q){int n=q.size()-1;V o(p.size()-n);for(int i=o.size()-1;i>=0;i--){double c=o[i]=p[i+n];for(int j=0;j<=n;j++)p[i+j]-=c*q[j];}return o;}
V&cyc(int n){if(!C.count(n)){V p(n+1);p[0]=-1;p[n]=1;for(int d=1;d<n;d++)if(n%d==0)p=dv(p,cyc(d));C[n]=p;}return C[n];}
int main(int c,char**v){int t=atoi(v[1]),N=atoi(v[2]);int seed=atoi(v[3]);double secs=atof(v[4]);mt19937 g(seed);
 auto U=[&]{return g()/4294967296.0;};
 vector<int> w(N+1),ph(N+1);for(int n=2;n<=N;n++){for(int a=1;a<=n;a++)if(n%a==0)w[n]+=mu(n/a)*min(a,t);ph[n]=cyc(n).size()-1;}
 vector<vector<pair<int,double>>> S(N+1);for(int n=2;n<=N;n++){V&p=cyc(n);for(int i=0;i<(int)p.size();i++)if(p[i])S[n].push_back({i,p[i]});}
 int best=1e9;auto t0=chrono::steady_clock::now();
 static double f[5000],h[5000];
 auto E=[&](vector<int>&e,int&deg,double&neg,int&W){deg=0;W=0;f[0]=1;for(int n=2;n<=N;n++)for(int k=0;k<e[n];k++){int D=ph[n];if(deg+D>1500)return 1e18;for(int i=0;i<=deg+D;i++)h[i]=0;for(auto&x:S[n])for(int i=0;i<=deg;i++)h[i+x.first]+=x.second*f[i];deg+=D;memcpy(f,h,sizeof(double)*(deg+1));W+=w[n];}
  neg=0;double mx=1;for(int i=0;i<=deg/2;i++)mx=max(mx,f[i]);for(int i=0;i<=deg/2;i++)if(f[i]<-1e-9*mx)neg+=1+0.3*log(1-f[i]);
  return deg+6.0*neg+12.0*max(0,W+1);};
 while(1){vector<int>e(N+1);e[2]=1+g()%8;e[3]=5+g()%30;e[5]=g()%8;if(N>=8)e[8]=g()%30;if(N>=12)e[12]=g()%35;if(N>=14)e[14]=g()%35;int d,W;double ng;double cur=E(e,d,ng,W);
  int IT=(c>5?atoi(v[5]):40000);for(int it=0;it<IT;it++){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>secs)return 0;double T=25*pow(0.02,(double)it/IT);auto o=e;int r=1+g()%3;while(r--){int n=2+g()%(N-1);int s=(U()<0.5||!e[n])?1:-1;if(U()<0.15)s*=1+g()%3;e[n]=max(0,e[n]+s);}
   double x=E(e,d,ng,W);if(x<cur||U()<exp((cur-x)/T)){cur=x;if(ng==0&&W<0&&d<best){best=d;printf("t=%d deg %d W %d:",t,d,W);for(int n=2;n<=N;n++)if(e[n])printf(" %d:%d",n,e[n]);puts("");fflush(stdout);}}else e=o;}}
}
