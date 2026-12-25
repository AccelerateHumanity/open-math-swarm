// independent verifier: reads lines "m tag: v1 ... vm", checks length m, values in [0,m-1], sonar property by definition.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char line[1<<22]; int f[100000]; static unsigned char seen[200001];
int main(){ int ok=0,bad=0,maxm=0;
  while(fgets(line,sizeof line,stdin)){
    int m=atoi(line); char*q=strchr(line,':'); if(!q){printf("noseq %d\n",m);bad++;continue;}
    q++; int n=0; char*e; while(1){ long v=strtol(q,&e,10); if(e==q)break; f[n++]=v; q=e; }
    int good=(n==m);
    for(int i=0;i<n&&good;i++) if(f[i]<0||f[i]>=m) good=0;
    for(int h=1;h<n&&good;h++){ memset(seen,0,2*m+1);
      for(int i=0;i+h<n;i++){ int d=f[i+h]-f[i]+m; if(seen[d]){good=0;break;} seen[d]=1; } }
    if(good){ok++; if(m>maxm)maxm=m;} else {bad++; printf("BAD %d\n",m);}
  }
  printf("ok=%d bad=%d maxm=%d\n",ok,bad,maxm);
}
