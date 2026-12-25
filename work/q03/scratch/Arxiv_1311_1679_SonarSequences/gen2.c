// For each m in [1,N] output a candidate m x m sonar sequence (values 0..m-1), with method tag.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int isprime(int n){if(n<2)return 0;for(int d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
static char seen[100000];
int f[100000];
int AMAX;
int main(int argc,char**argv){
  int N=atoi(argv[1]); AMAX=atoi(argv[2]); int M0=argc>3?atoi(argv[3]):1;
  for(int m=M0;m<=N;m++){
    int done=0;
    if(m<=2){ printf("%d small:",m); for(int i=0;i<m;i++)printf(" %d",i); printf("\n"); continue; }
    for(int k=0;k<=3 && !done;k++){ int p=m-k; if(p<3||!isprime(p))continue;
      if(k<=1){ for(int i=0;i<m;i++) f[i]=(int)((long)i*i%p); }
      else if(k==2){ for(int i=0;i<=p;i++) f[i]=(int)((long)i*i%p); f[p+1]=p+1; }
      else { for(int i=0;i<m;i++){ long x=i-1; f[i]=(int)(((x*x+1)%p+p)%p);} f[1]=p+1; f[p+2]=p+2; }
      printf("%d lift%d p=%d:",m,k,p); for(int i=0;i<m;i++)printf(" %d",f[i]); printf("\n"); done=1; }
    for(int p=m+1;!done && p<=m+80;p++){ if(!isprime(p))continue;
      for(int a=1;a<p&&a<=AMAX&&!done;a++) for(int t=0;t<p&&!done;t++){
        memset(seen,0,p);
        for(int i=0;i<m;i++){ long x=(t+i)%p; seen[a*x%p*x%p]=1; }
        int run=0,best=0,end=-1;
        for(int k=0;k<2*p;k++){ if(!seen[k%p]){run++; if(run>best){best=run;end=k%p;}} else run=0; }
        if(best>=p-m){ // unseen run ends at 'end'; start of interval = end+1
          int c=(end+1)%p;
          printf("%d window p=%d a=%d t=%d:",m,p,a,t);
          for(int i=0;i<m;i++){ long x=(t+i)%p; int v=(int)(((a*x%p*x%p)-c+p)%p); printf(" %d",v);} printf("\n"); done=1; }
      }
    }
    if(!done) printf("%d NOTFOUND\n",m);
    fflush(stdout);
  }
}
