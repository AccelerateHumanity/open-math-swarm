#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int isprime(int n){if(n<2)return 0;for(int d=2;d*d<=n;d++)if(n%d==0)return 0;return 1;}
int cnt[20000];
int main(int argc,char**argv){ int m=atoi(argv[1]); int PMAX=atoi(argv[2]);
 for(int p=m+1;p<=PMAX;p++){ if(!isprime(p))continue; int L=p-m; int best_overall=0;
  for(int a=1;a<p;a++){ memset(cnt,0,sizeof(int)*p);
    for(int i=0;i<m;i++){ long x=i; cnt[a*x%p*x%p]++; }
    for(int t=0;t<p;t++){
      // longest cyclic zero run
      int run=0,best=0; for(int k=0;k<2*p;k++){ if(!cnt[k<p?k:k-p]){run++; if(run>best)best=run;} else run=0; if(best>=L)break;}
      if(best>best_overall)best_overall=best;
      if(best>=L){ printf("FOUND m=%d p=%d a=%d t=%d\n",m,p,a,t); return 0;}
      long x=t; cnt[a*x%p*x%p]--; x=(t+m)%p; cnt[a*x%p*x%p]++;
    }
  }
  printf("m=%d p=%d none (best run %d need %d)\n",m,p,best_overall,L); fflush(stdout);
 }
}
