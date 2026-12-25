// Exact check that U_k(q) has nonnegative coefficients, for k in [K0,K1].
// Arithmetic: fixed-width two's complement multi-limb integers (exact as |coef| < 2^(64L-1)).
// [k,s] computed from [k,s-1] by multiplying by (1-q^{k-s+1}) and dividing by (1-q^s) (exact).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cstring>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int L;
static inline void addto(u64*a,const u64*b){u64 c=0;for(int i=0;i<L;i++){u128 t=(u128)a[i]+b[i]+c;a[i]=(u64)t;c=(u64)(t>>64);}}
static inline void subfrom(u64*a,const u64*b){u64 br=0;for(int i=0;i<L;i++){u128 t=(u128)a[i]-b[i]-br;a[i]=(u64)t;br=(u64)((t>>64)&1);}}
int main(int argc,char**argv){
  int K0=atoi(argv[1]),K1=atoi(argv[2]);
  for(int k=K0;k<=K1;k++){
    L=(k+8)/64+1;
    long D=(long)k*k/2+5*k+10; // upper bound on degree of U_k
    std::vector<u64> U((D+1)*L,0), B((long)(k*k/4+k+2)*L,0);
    // B = [k,0] = 1
    B[0]=1; long deg=0;
    for(int s=1;s<=k;s++){
      int t=k-s+1; long nd=deg+t-s; // deg [k,s] = s(k-s)
      // multiply by (1-q^t): from top down, B[i]-=B[i-t]
      long hi=deg+t; for(long i=hi;i>=t;i--){ if(i>deg){memcpy(&B[i*L],&B[(i-t)*L],8*L); for(int j=0;j<L;j++)B[i*L+j]=~B[i*L+j]; u64 one[16]={1}; addto(&B[i*L],one);} else subfrom(&B[i*L],&B[(i-t)*L]); }
      // careful: entries between deg+1 and t-1 are zero already (B sized large & zeroed)
      // divide by (1-q^s): B[i]+=B[i-s] ascending
      for(long i=s;i<=nd;i++) addto(&B[i*L],&B[(i-s)*L]);
      // clear above nd
      for(long i=nd+1;i<=hi;i++) memset(&B[i*L],0,8*L);
      deg=nd;
      if(s%2==0){ long e=(long)s*(s+2)/2; for(long i=0;i<=deg;i++) addto(&U[(i+e)*L],&B[i*L]); }
      if(s%3==0){ long l=s/3; long e=l*(9*l+5)/2; bool plus=(l%2==1);
        for(long i=0;i<=deg;i++){ if(plus) addto(&U[(i+e)*L],&B[i*L]); else subfrom(&U[(i+e)*L],&B[i*L]); } }
    }
    long neg=0,firstneg=-1;
    for(long i=0;i<=D;i++) if(U[i*L+L-1]>>63){neg++; if(firstneg<0)firstneg=i;}
    printf("k=%d negcoeffs=%ld first=%ld\n",k,neg,firstneg); fflush(stdout);
  }
}
