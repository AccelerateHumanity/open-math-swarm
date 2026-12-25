// independent streaming check: ring buffer + first M terms. a(n+1)=a(n-a(a(n))^2)+1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128; typedef uint32_t u32;
#define M (1u<<21)
#define RB (1u<<21)
static u32 F[M], ring[RB]; static i64 S[M];
int main(int c,char**v){ double lim=atof(v[1]); u64 end=(u64)atof(v[2]);
 const u64 N0=1300000000ULL, X0=3578272ULL; time_t t0=time(0);
 u128 cum=0; u64 cur=0; F[0]=0;S[0]=0;ring[0]=0; u64 filled=0;
 double mnR=9,mxR=0,mnE=9,mxE=-9,sc=0; double gmn=9,gmx=0,xmx=0; u64 last_gt130=0,last_bad=0; u64 nextrep=2048; double g=pow(2,0.25), ng=2048;
 u64 bmn=~0ULL,bmx=0; i64 emn=INT64_MAX,emx=INT64_MIN;
 for(u64 n=0;n<end;){
   if(cur>n||cur>=M){printf("FAIL/limit inner n=%lu cur=%lu\n",n,cur);return 1;}
   u64 f=F[cur]; if(f>n||f>=RB){printf("FAIL/limit guard n=%lu f=%lu\n",n,f);return 1;}
   cur=ring[(n-f)&(RB-1)]+1; n++;
   ring[n&(RB-1)]=cur; u64 sq=cur*cur; cum+=sq;
   if(n<M){F[n]=sq; S[n]=(i64)cum; if(sq>>32)return 2;}
   i64 e=(i64)n-S[cur];
   if(n<=N0){ // exact per-term statistics
     double R=(double)sq/n, q=(double)e/n;
     if(R<mnR)mnR=R; if(R>mxR)mxR=R; if(q<mnE)mnE=q; if(q>mxE)mxE=q;
     double L=log(n>1?n:2); double z=fabs(q)*L*L; if(z>sc)sc=z; if(z>1)last_bad=n;
     if(n>1024){if(R<gmn)gmn=R;if(R>gmx)gmx=R;}
     if(sq*100>n*130)last_gt130=n;
     if(n==1024||n==X0||n==X0-1||n==N0)printf("S(%lu)=%lu%018lu a=%lu R=%.6f S/n^2=%.6f\n",n,(u64)(cum/1000000000000000000ULL),(u64)(cum%1000000000000000000ULL),cur,R,(double)cum/n/n);
     if(n==N0){printf("1024<n<=N: R in [%.6f,%.6f]; last n with R>1.30: %lu; last n with |E|ln^2/n>1: %lu\n",gmn,gmx,last_gt130,last_bad);fflush(stdout);}
   } else {
     if(cur<bmn)bmn=cur; if(cur>bmx)bmx=cur; if(e<emn)emn=e; if(e>emx)emx=e;
     if((n&1023)==0){ double lo=(double)bmn*bmn/n, hi=(double)bmx*bmx/(n-1023);
       if(lo<mnR)mnR=lo; if(hi>mxR)mxR=hi; double a=(double)emn/(n-1023),b=(double)emx/(n-1023); if(a<mnE)mnE=a; if(b>mxE)mxE=b;
       double L=log(n),z=fmax(fabs(a),fabs(b))*L*L; if(z>sc)sc=z;
       bmn=~0ULL;bmx=0;emn=INT64_MAX;emx=INT64_MIN;
       if((n&0xfffffff)==0&&time(0)-t0>lim){printf("time stop\n");nextrep=n;}
     }}
   if(n==nextrep){printf("n<=%.5g R[%.5f,%.5f] E/n[%.7f,%.7f] max|E|ln^2/n=%.4f predicted at n'=S(n)=%.4g: R=%.5f  t=%ld\n",(double)n,mnR,mxR,mnE,mxE,sc,(double)cum,(double)n*n/(double)cum,(long)(time(0)-t0));fflush(stdout);
     mnR=9;mxR=0;mnE=9;mxE=-9;sc=0; if(time(0)-t0>lim)return 0; do{ng*=sqrt(2); nextrep=((u64)ng)&~1023ULL;}while(nextrep<=n);}
 } }
