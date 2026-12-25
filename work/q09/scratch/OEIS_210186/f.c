#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// f(m) = least n such that some i<j<=n has m | P_i+P_j (i.e. m fails for all n' >= f(m)); cap at NMAX+1
#define NMAX 6000
int main(int argc,char**argv){
  long M=atol(argv[1]);
  int np=0; static long ps[NMAX+1];
  char*sv=calloc(200000,1); for(long x=2;x<200000&&np<NMAX;x++){if(!sv[x]){ps[np++]=x;for(long y=x*x;y<200000;y+=x)sv[y]=1;}}
  int *mark=calloc(M+1,sizeof(int)); int *f=calloc(M+1,sizeof(int));
  for(long m=2;m<=M;m++){
    long P=1; f[m]=NMAX+1;
    for(int k=0;k<NMAX;k++){ P=P*ps[k]%m; long neg=(m-P)%m; if(mark[neg]==(int)m){f[m]=k+1;break;} mark[P]=(int)m; }
  }
  // a(n) = least m with f(m) > n
  long cur=2;
  for(int n=1;n<=NMAX;n++){
    while(cur<=M && f[cur]<=n) cur++;
    if(cur>M){printf("ran out at n=%d\n",n);return 0;}
    int isp=1; for(long d=2;d*d<=cur;d++) if(cur%d==0){isp=0;break;}
    if(!isp || (n>1 && cur>=(long)n*n) || n%500==0) printf("%d %ld%s%s\n",n,cur,isp?"":" COMPOSITE",(n>1&&cur>=(long)n*n)?" BIG":"");
  }
}
