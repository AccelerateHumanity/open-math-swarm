// Monte Carlo estimate of N*DR via Lemmas 1 and 2: average of N*(1+1_fresh)/t over random words.
#include <cstdio>
#include <random>
#include <vector>
#include <cmath>
int main(){ std::mt19937_64 g(1);
 for(int k: {8,12,16}) for(double a: {0.05,0.5,1.0,2.0,3.0,4.0,6.0}){ size_t N=1u<<k,w=a*N; int R= k==16?300:3000; double S=0,S2=0;
  for(int r=0;r<R;r++){ std::vector<char> c(N,0); size_t x=g()&(N-1),t=0; bool f=false;
   for(size_t i=0;i<=w;i++){ if(i) x=((x<<1)|((g()>>40)&1))&(N-1); f=!c[x]; if(f){c[x]=1;t++;} }
   double v=double(N)*(1+f)/t; S+=v;S2+=v*v; }
  double m=S/R; printf("k=%d a=%.2f N*DR=%.4f +- %.4f  coth(a/2)=%.4f\n",k,a,m,std::sqrt((S2/R-m*m)/R),1/std::tanh(a/2)); } }
