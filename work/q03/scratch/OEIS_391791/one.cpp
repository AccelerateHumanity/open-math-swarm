// exact openingScore(n,c) for one opening c.  W_r(set,d)=sum over 2^r futures of |final diff| under optimal play.
// Row stored as W(d0) (double, exact <2^53) + half-differences (W(d+2)-W(d))/2 <= 2^r, u16 for r<=15, u32 above.
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; typedef uint16_t h;
struct Layer{int r; vector<double> base; vector<size_t> off; h*a=0; u*b=0; size_t tot=0;
 void alloc(){ if(r<=15)a=(h*)malloc(tot*2+8); else b=(u*)malloc(tot*4+8); if(!a&&!b){puts("oom");exit(1);} }
 void fre(){free(a);free(b);a=0;b=0;}};
int main(int ac,char**av){int n=atoi(av[1]),c0=atoi(av[2]);int S=n*(n+1)/2,M=n-1;size_t N=1ull<<M;
 vector<int> val;for(int c=1;c<=n;c++)if(c!=c0)val.push_back(c);
 vector<u> rk(N),ord(N);vector<size_t> st(M+2,0);
 for(size_t m=0;m<N;m++)st[__builtin_popcount(m)+1]++;for(int i=0;i<=M;i++)st[i+1]+=st[i];
 {auto p=st;for(size_t m=0;m<N;m++){int r=__builtin_popcount(m);rk[m]=p[r]-st[r];ord[p[r]++]=m;}}
 auto sum=[&](u m){int s=0;while(m){s+=val[__builtin_ctz(m)];m&=m-1;}return s;};
 Layer P,Q;P.r=0;P.base={(double)(S&1)};P.off={0};P.tot=S/2;P.alloc();for(int i=0;i<S/2;i++)P.a[i]=1;
 for(int r=1;r<=M;r++){Q=Layer();Q.r=r;size_t cnt=st[r+1]-st[r];Q.base.resize(cnt);Q.off.resize(cnt);size_t tot=0;
  for(size_t q=0;q<cnt;q++){Q.off[q]=tot;tot+=(S-sum(ord[st[r]+q]))/2;}Q.tot=tot;Q.alloc();
  #pragma omp parallel for schedule(dynamic,1000)
  for(size_t q=0;q<cnt;q++){u m=ord[st[r]+q];int U=S-sum(m),p=U&1,L=U/2+1;double A[520],B[520],T[520];for(int i=0;i<L;i++)A[i]=B[i]=0;
   for(u t=m;t;t&=t-1){int b=__builtin_ctz(t),c=val[b];size_t k=rk[m^(1u<<b)];int LL=(U+c)/2+1;
    double x=P.base[k];size_t o=P.off[k];T[0]=x;
    if(P.a){const h*z=P.a+o;for(int i=1;i<LL;i++){x+=2.0*z[i-1];T[i]=x;}}else{const u*z=P.b+o;for(int i=1;i<LL;i++){x+=2.0*z[i-1];T[i]=x;}}
    int pc=(p+c)&1,s=(p+c-pc)/2;for(int i=0;i<L;i++)A[i]=A[i]>T[i+s]?A[i]:T[i+s];
    int i=0;for(;i<L&&2*i+p<c;i++)B[i]=max(B[i],T[(c-2*i-p-pc)/2]);
    int sh=(c-p+pc)/2;for(;i<L;i++)B[i]=B[i]>T[i-sh]?B[i]:T[i-sh];}
   Q.base[q]=A[0]+B[0];size_t o=Q.off[q];
   for(int i=1;i<L;i++){double df=(A[i]+B[i]-A[i-1]-B[i-1])/2;if(df<0||df>(double)(1u<<r)||df!=floor(df)){puts("BAD");exit(2);}
     if(Q.a)Q.a[o+i-1]=(h)df;else Q.b[o+i-1]=(u)df;}}
  P.fre();P=std::move(Q);}
 double x=P.base[0];for(int i=0;i<c0/2;i++)x+=2.0*(P.a?P.a[i]:P.b[i]);
 printf("n=%d c=%d score=%.0f\n",n,c0,((double)S*pow(2,n-1)+x)/2);fflush(stdout);}
