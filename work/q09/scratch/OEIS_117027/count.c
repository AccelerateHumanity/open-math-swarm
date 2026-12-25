/* sign counts of a(n); odd-only segmented sieve; prints at checkpoints. usage: count LIMIT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u;
#define S (1u<<18)
int main(int c,char**v){u M=strtoull(v[1],0,10);u r=1;while(r*r<=M)r++;
 char*s=calloc(r+1,1);unsigned*b=malloc(4*(r/2+10));u*nx=malloc(8*(r/2+10));int k=0;
 for(u i=3;i<=r;i+=2)if(!s[i]){b[k]=i;nx[k++]=(i*i)/2;for(u j=i*i;j<=r;j+=2*i)s[j]=1;}
 static char f[S];u q[4];int n=1;q[0]=2;u P=0,N=0,Z=0,T=0,ex=0,cp=100;
 for(u lo=0;2*lo<M;lo+=S){memset(f,1,S);if(!lo)f[0]=0;
  for(int i=0;i<k;i++){u j=nx[i];if((u)b[i]*b[i]>2*(lo+S))break;for(j-=lo;j<S;j+=b[i])f[j]=0;nx[i]=j+lo;}
  for(unsigned i=0;i<S;i++)if(f[i]){u p=2*(lo+i)+1;if(p>M)break;q[n++]=p;if(n==4){n=0;
   long long g1=q[1]-q[0],g2=q[2]-q[1],g3=q[3]-q[2];__int128 d=(__int128)q[0]*(g3-g1)-(__int128)g1*(g1+g2);
   if(d>0)P++;else if(d<0)N++;else Z++;if(g1==g3)T++;if((d>0)!=(g3>g1))ex++;
   u B=P+N+Z;if(B==cp){printf("N=%llu p=%llu P=%llu Neg=%llu zero=%llu ratio=%.6f ties=%.5f exc=%llu\n",B,q[3],P,N,Z,(double)P/N,(double)T/B,ex);fflush(stdout);
     u t=cp;while(t%10==0)t/=10;cp=t==1?cp*2:t==2?cp/2*5:cp*2;}}}}
 u B=P+N+Z;printf("END limit=%llu N=%llu P=%llu Neg=%llu ratio=%.6f ties=%.5f exc=%llu\n",M,B,P,N,(double)P/N,(double)T/B,ex);}
