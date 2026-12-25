#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// For each m in [2,MAXM], find prime p>=m (p<=m+GAPLIM) and a,b with window i=0..m-1 of a i^2+b i mod p
// fitting in cyclic interval of length m.  m=p+1 also trivially via p.
int isprime(int n){if(n<2)return 0;for(int d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int main(int argc,char**argv){
  int MAXM=atoi(argv[1]);
  static char seen[200000];
  for(int m=2;m<=MAXM;m++){
    if(isprime(m)||isprime(m-1)){printf("%d trivial\n",m);continue;}
    int found=0;
    for(int p=m+1;p<=m+60 && !found;p++){ if(!isprime(p))continue;
      for(int a=1;a<p && !found;a++) for(int b=0;b<p && !found;b++){
        memset(seen,0,p);
        long v=0; // a i^2 + b i incremental
        for(int i=0;i<m;i++){ v=((long)a*i%p*i + (long)b*i)%p; seen[v]=1;}
        // max cyclic gap of unseen run
        int run=0,best=0,first=-1;
        // compute longest cyclic run of zeros
        int tot=0; for(int k=0;k<2*p;k++){ if(!seen[k%p]){run++; if(run>best)best=run;} else run=0; }
        if(best>=p) best=p;
        if(best>=p-m){ printf("%d p=%d a=%d b=%d\n",m,p,a,b); found=1;}
      }
    }
    if(!found) printf("%d NOTFOUND\n",m);
    fflush(stdout);
  }
}
