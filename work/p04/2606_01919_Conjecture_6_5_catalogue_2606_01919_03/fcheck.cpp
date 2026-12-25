// Floating-point check of H_k(q) >= 0 with rigorous margin.
// A = sum_l q^{2l(l+1)}[k;2l], B = sum_l q^{l(8l+3)}[k;4l]; both have nonnegative
// summands computed by q-Pascal additions only, so relative error <= (2k+10)*u.
// We require A_d >= B_d * (1+eps)/(1-eps) whenever B_d>0, eps=(4k+20)*2^-53.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int K=atoi(argv[1]); int K0=argc>2?atoi(argv[2]):19;
  vector<vector<double>> row(1,vector<double>(1,1.0)), nw;
  for(int n=1;n<=K;n++){
    nw.assign(n+1,{});
    for(int j=0;j<=n;j++){
      vector<double>&c=nw[j]; c.assign((size_t)j*(n-j)+1,0.0);
      if(j>=1){auto&a=row[j-1]; for(size_t i=0;i<a.size();i++) c[i]+=a[i];}
      if(j<=n-1){auto&b=row[j]; for(size_t i=0;i<b.size();i++) c[i+j]+=b[i];}
    }
    swap(row,nw);
    if(n<K0) continue;
    int k=n; size_t D=0;
    for(int l=1;2*l<=k;l++) D=max(D,(size_t)(2*l*(l+1)+2*l*(k-2*l)));
    vector<double> A(D+1,0),B(D+1,0);
    for(int l=1;2*l<=k;l++){size_t s=2*l*(l+1); auto&r=row[2*l]; for(size_t i=0;i<r.size();i++) A[s+i]+=r[i];}
    for(int l=1;4*l<=k;l++){size_t s=(size_t)l*(8*l+3); auto&r=row[4*l]; for(size_t i=0;i<r.size();i++) B[s+i]+=r[i];}
    double eps=(4.0*k+20)*ldexp(1.0,-53); double f=(1+eps)/(1-eps);
    double worst=0; size_t wd=0; int fail=0;
    for(size_t d=0;d<=D;d++){ if(!isfinite(A[d])||!isfinite(B[d])) fail=1; if(B[d]>0){ double r=B[d]/A[d]; if(!(A[d]>=B[d]*f)) fail=1; if(r>worst){worst=r;wd=d;} } }
    printf("k=%d D=%zu maxratio=%.6f at d=%zu %s\n",k,D,worst,wd,fail?"FAIL":"ok"); fflush(stdout);
  }
}
