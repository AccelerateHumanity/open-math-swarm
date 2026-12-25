// Free energies (1/N) log Z_{N,M}, Z_{n,m}=B_{n,m} Z_{n-1,m-1}+Z_{n-1,m}, for null RSM, BMM, SW(1, scale 1/2).
#include <bits/stdc++.h>
using namespace std;
mt19937_64 rng(12345);
static inline double lae(double a,double b){ if(a<b) swap(a,b); if(b==-INFINITY) return a; return a+log1p(exp(b-a)); }
double run(int model,int N,int M){
  vector<double> L(M+1,-INFINITY), Ln(M+1); L[0]=0;
  vector<int> Y(M+1); for(int j=1;j<=M;j++) Y[j]=rng()&1;
  exponential_distribution<double> ex(2.0); // rate 2 -> mean 1/2
  for(int n=1;n<=N;n++){
    int X=rng()&1; Ln[0]=0;
    int top=min(n,M);
    for(int m=1;m<=top;m++){
      double lb;
      if(model==0) lb = (X==Y[m])?0:-INFINITY;
      else if(model==1) lb = (rng()&1)?0:-INFINITY;
      else lb = log(ex(rng));
      Ln[m]=lae(lb+L[m-1], L[m]);
    }
    for(int m=top+1;m<=M;m++) Ln[m]=-INFINITY;
    swap(L,Ln);
  }
  return L[M]/N;
}
int main(int argc,char**argv){
  int N=atoi(argv[1]); int reps=atoi(argv[2]);
  for(int k=1;k<argc-2;k++){}
  double alphas[]={0.05,0.1,0.15,0.2,0.25,0.3,0.35,0.4,0.45,0.48};
  for(double a:alphas){
    int M=(int)(a*N);
    double s[3]={0,0,0}, s2[3]={0,0,0};
    for(int r=0;r<reps;r++) for(int mo=0;mo<3;mo++){ double v=run(mo,N,M); s[mo]+=v; s2[mo]+=v*v; }
    double ann = (lgamma(N+1.0)-lgamma(M+1.0)-lgamma(N-M+1.0))/N - (double)M/N*log(2.0);
    printf("alpha=%.3f ann=%.6f null=%.6f(+-%.6f) BMM=%.6f(+-%.6f) SW=%.6f(+-%.6f)\n",a,ann,
      s[0]/reps,sqrt(max(0.0,s2[0]/reps-pow(s[0]/reps,2))/reps), s[1]/reps,sqrt(max(0.0,s2[1]/reps-pow(s[1]/reps,2))/reps), s[2]/reps,sqrt(max(0.0,s2[2]/reps-pow(s[2]/reps,2))/reps));
    fflush(stdout);
  }
}
