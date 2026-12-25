// for each prime p in (m,P]: longest cyclic run of residues missed by a x^2, x in window of length m, over all a,t
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){int M0=atoi(v[1]),M1=atoi(v[2]),P=atoi(v[3]);
for(int m=M0;m<=M1;m++){int ok=0;for(int p=m+1;p<=P;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0)q=0;if(!q)continue;
 int best=0,ba=0,bt=0;static int cnt[5000];
 for(int a=1;a<p&&a<=20;a++){for(int i=0;i<p;i++)cnt[i]=0;for(int x=0;x<m;x++)cnt[(long)a*x%p*x%p]++;
  for(int t=0;t<p;t++){ int run=0;for(int i=0;i<p+best+2;i++){int k=i>=p?i-p:i;if(cnt[k])run=0;else if(++run>best){best=run;ba=a;bt=t;}}
   int y=t,z=(t+m)%p;cnt[(long)a*y%p*y%p]--;cnt[(long)a*z%p*z%p]++;}}
 int hit=best>=p-m;ok|=hit;printf("m=%d p=%d best=%d need=%d a=%d t=%d %s\n",m,p,best,p-m,ba,bt,hit?"HIT":"");fflush(stdout);if(hit)break;}
 }}
